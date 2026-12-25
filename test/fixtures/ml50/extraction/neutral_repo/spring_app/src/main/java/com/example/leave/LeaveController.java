package com.example.leave;

import jakarta.validation.constraints.Min;
import org.springframework.web.bind.annotation.PostMapping;
import org.springframework.web.bind.annotation.RestController;
import org.springframework.web.bind.annotation.ModelAttribute;
import org.springframework.web.bind.annotation.PathVariable;
import org.springframework.web.server.ResponseStatusException;
import org.springframework.http.HttpStatus;
import jakarta.validation.Valid;

@RestController
public class LeaveController {
    private final LeavePolicy policy;
    public LeaveController(LeavePolicy policy) { this.policy = policy; }
    public static class Request {
        @Min(1) private int days;
        public int getDays() { return days; }
        public void setDays(int days) { this.days = days; }
    }

    @PostMapping("/leave/{id}/approve")
    public String approve(@PathVariable("id") long id, @Valid @ModelAttribute Request request) {
        int days = request.getDays();
        if (days <= 0) {
            throw new ResponseStatusException(HttpStatus.BAD_REQUEST);
        }
        if (!policy.approve(days, 10)) throw new ResponseStatusException(HttpStatus.FORBIDDEN);
        return "approved";
    }
}
