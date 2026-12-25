if (!variable_global_exists("ml144_next")) global.ml144_next = 0;
self.actor_index = global.ml144_next;
global.ml144_next += 1;
self.case_id = 0;
self.samples = [-10.5, -1.0, -0.5, 0.0, 0.5, 1.0, 9.5, 10.0, 10.5];
