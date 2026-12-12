//! Identifiers that keep a builder's handles from crossing into another builder.

/// Identifies one builder. Its handles carry it, and the builder checks it on every use.
///
/// Identifiers are not part of what a builder makes, so they do not affect its contents.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct BuilderId(u32);

impl BuilderId {
    /// Returns an identifier that no other builder in this process has.
    #[expect(
        clippy::disallowed_types,
        reason = "a process-wide counter is the only way to tell builders apart without \
                  threading state through every caller, and it never affects circuit contents"
    )]
    pub(crate) fn fresh() -> Self {
        use core::sync::atomic::{AtomicU32, Ordering};

        static NEXT: AtomicU32 = AtomicU32::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        assert_ne!(id, u32::MAX, "builder identifiers exhausted");
        Self(id)
    }
}
