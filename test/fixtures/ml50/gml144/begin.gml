if (self.case_id >= 243) exit;
var _ix = (self.case_id + self.actor_index * 17) mod 243;
var _kind = _ix div 81;
self.target_id = undefined;
if (_kind == 1) self.target_id = noone;
if (_kind == 2) self.target_id = self.id;
self.points = self.samples[(_ix div 9) mod 9];
self.bonus = self.samples[_ix mod 9];
self.pending = 0.0;
if (!is_undefined(self.target_id)) {
    if (self.target_id != noone) self.pending = self.bonus;
}
