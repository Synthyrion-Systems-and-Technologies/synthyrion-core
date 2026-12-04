// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Loaded AI models — the train-Python / run-Rust seam.
//!
//! An AI model is *trained* offline (Python/sandbox, floats, gradients), then **quantized** and exported
//! as a compact weight blob. This module loads that blob and runs **integer-only inference** in the hot
//! path, implementing the [`Predictor`](crate::Predictor) trait — so an AI-trained forecaster is a
//! drop-in for the hand-written online models, wireable in the kernel/relay with no FPU.
//!
//! Governance: a loaded model is an AI artifact. Before it is trusted in production it must clear the AI
//! gate (`synthyrion_ai_gate`) — validated against known-answer vectors and independently confirmed by an
//! air-gapped validator. This module is the *runtime*; the gate is the *admission*.

use alloc::vec;
use alloc::vec::Vec;

use crate::Predictor;

/// A pre-trained, quantized **autoregressive linear model**: it forecasts the next value as a fixed
/// linear combination of the last `n` observations. `forecast = (Σ history[i]·weight[i]) / scale + bias`.
/// The offline trainer picks the weights; here we only run integer inference.
#[derive(Clone, Debug)]
pub struct LinearModel {
    weights: Vec<i32>, // one per history slot; convention: index 0 = oldest, n-1 = newest
    bias: i64,
    scale: i64, // fixed-point divisor for the weighted sum (must be non-zero)
    history: Vec<i64>,
    mae: i64,
    seen: usize,
}

impl LinearModel {
    /// Load a model from an exported weight blob. Big-endian layout:
    /// `[u16 n][i64 bias][i64 scale][i32 × n weights]`. Returns `None` if malformed or `scale == 0`.
    pub fn load(blob: &[u8]) -> Option<LinearModel> {
        if blob.len() < 18 {
            return None;
        }
        let n = u16::from_be_bytes([blob[0], blob[1]]) as usize;
        let bias = i64::from_be_bytes(blob[2..10].try_into().ok()?);
        let scale = i64::from_be_bytes(blob[10..18].try_into().ok()?);
        if scale == 0 || blob.len() != 18 + n * 4 {
            return None;
        }
        let mut weights = Vec::with_capacity(n);
        for i in 0..n {
            let off = 18 + i * 4;
            weights.push(i32::from_be_bytes(blob[off..off + 4].try_into().ok()?));
        }
        Some(LinearModel { weights, bias, scale, history: vec![0; n], mae: 0, seen: 0 })
    }

    /// Serialize weights into the blob format (used by the offline exporter + for round-trip tests).
    pub fn to_blob(weights: &[i32], bias: i64, scale: i64) -> Vec<u8> {
        let mut b = Vec::with_capacity(18 + weights.len() * 4);
        b.extend_from_slice(&(weights.len() as u16).to_be_bytes());
        b.extend_from_slice(&bias.to_be_bytes());
        b.extend_from_slice(&scale.to_be_bytes());
        for w in weights {
            b.extend_from_slice(&w.to_be_bytes());
        }
        b
    }

    /// How many observations the model has seen (it is fully warmed once `seen >= weights.len()`).
    pub fn warmed(&self) -> bool {
        self.seen >= self.weights.len()
    }
}

impl Predictor for LinearModel {
    fn predict(&self) -> i64 {
        let mut acc: i128 = 0;
        for (h, w) in self.history.iter().zip(self.weights.iter()) {
            acc += (*h as i128) * (*w as i128);
        }
        (acc / self.scale as i128) as i64 + self.bias
    }

    fn observe(&mut self, actual: i64) {
        let err = actual - self.predict();
        self.mae = (self.mae * 7 + err.abs()) / 8;
        if !self.history.is_empty() {
            self.history.rotate_left(1); // drop oldest
            let last = self.history.len() - 1;
            self.history[last] = actual; // newest at the end
        }
        if self.seen < self.weights.len() {
            self.seen += 1;
        }
    }

    fn mae(&self) -> i64 {
        self.mae
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn blob_round_trips() {
        let blob = LinearModel::to_blob(&[10, -20, 30], 5, 1000);
        let m = LinearModel::load(&blob).unwrap();
        assert_eq!(m.weights, vec![10, -20, 30]);
        assert_eq!(m.bias, 5);
        assert_eq!(m.scale, 1000);
    }

    #[test]
    fn rejects_malformed_blobs() {
        assert!(LinearModel::load(&[0, 1]).is_none()); // too short
        let mut blob = LinearModel::to_blob(&[1, 2], 0, 0); // scale 0
        assert!(LinearModel::load(&blob).is_none());
        blob = LinearModel::to_blob(&[1, 2], 0, 5);
        blob.push(0xFF); // trailing junk -> length mismatch
        assert!(LinearModel::load(&blob).is_none());
    }

    #[test]
    fn persistence_model_forecasts_the_last_value() {
        // weights = [0,0,scale] -> forecast = newest observation (a "next = last" model)
        let m_blob = LinearModel::to_blob(&[0, 0, 1000], 0, 1000);
        let mut m = LinearModel::load(&m_blob).unwrap();
        for v in [10, 20, 30] {
            m.observe(v);
        }
        assert!(m.warmed());
        assert_eq!(m.predict(), 30);
        m.observe(45);
        assert_eq!(m.predict(), 45);
    }

    #[test]
    fn averaging_model_forecasts_the_window_mean() {
        // weights = [scale/3, scale/3, scale/3] -> forecast ~ mean of the last 3
        let s = 3000;
        let m_blob = LinearModel::to_blob(&[1000, 1000, 1000], 0, s);
        let mut m = LinearModel::load(&m_blob).unwrap();
        for v in [30, 60, 90] {
            m.observe(v);
        }
        assert_eq!(m.predict(), 60); // (30+60+90)/3
    }

    #[test]
    fn a_loaded_model_is_a_drop_in_predictor() {
        // used only through the Predictor trait -> interchangeable with the hand-written models
        fn forecast_after(mut p: impl Predictor, xs: &[i64]) -> i64 {
            for &x in xs {
                p.observe(x);
            }
            p.predict()
        }
        let blob = LinearModel::to_blob(&[0, 0, 1000], 0, 1000);
        assert_eq!(forecast_after(LinearModel::load(&blob).unwrap(), &[5, 6, 7]), 7);
    }
}
