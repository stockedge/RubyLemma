// Neutral Verus negative smoke proof for the dependency-registry inventory.
//
// The postcondition deliberately contradicts the implementation. The real
// verification run must report an error and must never be accepted as proof.
use vstd::prelude::*;

verus! {

fn allowed_negative(actor: u64, applicant: u64) -> (r: bool)
    ensures r == (actor == applicant)
{
    actor != applicant
}

fn main() {}

}
