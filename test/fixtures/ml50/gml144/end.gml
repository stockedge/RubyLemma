if (self.case_id >= 243) exit;
if (is_undefined(self.target_id)) {
    self.outcome = "waiting";
} else if (self.target_id == noone) {
    self.outcome = "absent";
} else if (self.points >= 10.0) {
    self.outcome = "won";
} else {
    self.outcome = "playing";
}
self.pending = 0.0;
show_debug_message("ML144 " + string(self.case_id) + " " + string(self.actor_index)
    + " " + string_format(self.points * 2, 0, 0) + " " + self.outcome);
self.case_id += 1;
