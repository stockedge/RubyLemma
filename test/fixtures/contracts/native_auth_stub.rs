// Neutral fixture for the dependency registry. This is not a production Gem.
pub fn allowed(actor_id: u64, applicant_id: u64) -> bool {
    actor_id != applicant_id
}
