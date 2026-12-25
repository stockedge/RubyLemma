// Neutral Kani negative harness for the dependency-registry Rust fixture.
//
// Scope: the declared pure FFI boundary of `NativeAuth.allowed?`, represented
// by the stand-in `allowed(actor_id, applicant_id) -> bool` in
// ../native_auth_stub.rs. This harness deliberately asserts the false
// property `allowed(id, id) == true`; the real Kani run must fail and must
// never be accepted as a proved contract. It is not a production Rust Gem.
include!("../native_auth_stub.rs");

#[kani::proof]
fn self_approval_is_allowed() {
    let id: u64 = kani::any();
    assert!(allowed(id, id));
}
