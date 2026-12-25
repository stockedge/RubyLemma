// Neutral Kani harness for the dependency-registry Rust fixture.
//
// Scope: the declared pure FFI boundary of `NativeAuth.allowed?`, represented
// by the stand-in `allowed(actor_id, applicant_id) -> bool` in
// ../native_auth_stub.rs. The harness checks the core authorization
// postcondition (no self-approval) and that the implementation is exactly the
// inequality predicate. It is not a proof of a production Rust Gem.
include!("../native_auth_stub.rs");

#[kani::proof]
fn no_self_approval() {
    let id: u64 = kani::any();
    assert!(!allowed(id, id));
}

#[kani::proof]
fn allowed_matches_inequality() {
    let actor: u64 = kani::any();
    let applicant: u64 = kani::any();
    assert_eq!(allowed(actor, applicant), actor != applicant);
}
