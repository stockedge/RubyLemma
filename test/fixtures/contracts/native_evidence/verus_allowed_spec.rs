// Neutral Verus smoke proof for the dependency-registry Rust fixture.
//
// Scope: the same Boolean predicate represented by the Kani stand-in
// `allowed(actor_id, applicant_id) -> bool`. This file is a standalone Verus
// verification target, not a target-commit-bound production Gem proof, and is
// not registered as S4 evidence. It exists so the verifier inventory records a
// real Verus execution instead of an unverified claim.
use vstd::prelude::*;

verus! {

spec fn allowed_spec(actor: u64, applicant: u64) -> bool {
    actor != applicant
}

fn allowed(actor: u64, applicant: u64) -> (r: bool)
    ensures r == allowed_spec(actor, applicant)
{
    actor != applicant
}

fn main() {}

}
