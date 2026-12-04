// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The anchor pin and the name binding on [`Admitted`]** (lane KERNEL8, 2026-09-13).
//!
//! Split out of `lib.rs` rather than appended to it: `lib.rs` would otherwise cross the R2 file-size
//! threshold (`synthyrion_suitectl regress` measured 1,221 lines against 1,200 with these methods inline). The
//! methods are the same `impl Admitted` block, in the same crate, so they read the token's private fields
//! exactly as they would in `lib.rs`; nothing outside this crate gains access to anything.

use crate::Admitted;

impl Admitted {
    /// The registered anchor this admission verified under (KERNEL8). Always provisioned: the gate mints no
    /// grant under any other key.
    pub fn role(&self) -> synthyrion_admit::Anchor {
        self.role
    }

    /// `(app id, segment id)` the admitted name was measured under, or `None` for a token minted from a
    /// bare name.
    pub fn subject(&self) -> Option<(u64, u64)> {
        if self.bound {
            Some((self.app_id, self.segment))
        } else {
            None
        }
    }

    /// **THE ANCHOR PIN.** `Ok(role)` only if this admission's anchor is one of `required` — see
    /// `synthyrion_admit::pin::require` for the refusals (an empty or all-unprovisioned requirement refuses, it
    /// does not skip). A consumer that runs code names the anchors it trusts HERE rather than trusting the
    /// whole registry.
    pub fn require(&self, required: &[synthyrion_admit::Anchor]) -> Result<synthyrion_admit::Anchor, synthyrion_admit::PinRefusal> {
        synthyrion_admit::pin::require(self.role, required)
    }

    /// **THE NAME BINDING, FOR BYTES.** `Ok` only if `image` — as the single segment this token recorded —
    /// has exactly the content name the gate admitted. Recomputed with `synthyrion_admit::content_name`, the one
    /// naming rule; a token minted without a subject cannot be bound and is refused
    /// (`PinRefusal::NoBoundSubject`) rather than compared against a guessed app id.
    pub fn binds_image(&self, image: &[u8]) -> Result<(), synthyrion_admit::PinRefusal> {
        let Some((app_id, segment)) = self.subject() else {
            return Err(synthyrion_admit::PinRefusal::NoBoundSubject);
        };
        if synthyrion_admit::content_name(app_id, &[(segment, image)]) == self.name {
            Ok(())
        } else {
            Err(synthyrion_admit::PinRefusal::NotTheAdmittedBytes)
        }
    }

    /// **THE NAME BINDING, FOR A NAME** the consumer computed itself from what it holds (e.g. a sealed
    /// blob's own content name). `Ok` only if it is the admitted name, compared in full.
    pub fn binds_name(&self, name: &[u8; 64]) -> Result<(), synthyrion_admit::PinRefusal> {
        if *name == self.name {
            Ok(())
        } else {
            Err(synthyrion_admit::PinRefusal::NotTheAdmittedBytes)
        }
    }

    /// [`require`](Self::require) then [`binds_image`](Self::binds_image): the whole check an entry point
    /// that is about to run `image` applies. Anchor first, so a token under the wrong key is reported as
    /// that even when its bytes also differ.
    pub fn pin_image(
        &self,
        required: &[synthyrion_admit::Anchor],
        image: &[u8],
    ) -> Result<synthyrion_admit::Anchor, synthyrion_admit::PinRefusal> {
        let role = self.require(required)?;
        self.binds_image(image)?;
        Ok(role)
    }
}
