// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
use drv_net::driver::*;

#[test]
fn virtio_vendor_is_correct() {
    // Verify VIRTIO_VENDOR constant from specification
    assert_eq!(VIRTIO_VENDOR, 0x1AF4);
}

#[test]
fn virtio_net_device_transitional_is_correct() {
    // Verify VIRTIO_NET_DEVICE_TRANSITIONAL constant from specification
    assert_eq!(VIRTIO_NET_DEVICE_TRANSITIONAL, 0x1000);
}

#[test]
fn reg_device_features_is_correct() {
    // Verify REG_DEVICE_FEATURES constant from specification
    assert_eq!(REG_DEVICE_FEATURES, 0x00);
}
