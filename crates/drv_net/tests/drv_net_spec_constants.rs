// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
use drv_net::driver::{VIRTIO_VENDOR, VIRTIO_NET_DEVICE_TRANSITIONAL, REG_DEVICE_FEATURES};

#[test]
fn test_virtio_vendor_value() {
    assert_eq!(VIRTIO_VENDOR, 0x1AF4);
}

#[test]
fn test_virtio_net_device_transitional_value() {
    assert_eq!(VIRTIO_NET_DEVICE_TRANSITIONAL, 0x1000);
}

#[test]
fn test_reg_device_features_value() {
    assert_eq!(REG_DEVICE_FEATURES, 0x00);
}
