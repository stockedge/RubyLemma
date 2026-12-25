package com.example.leave;

import org.springframework.stereotype.Service;

@Service
public class LeavePolicy {
    public boolean approve(int requestDays, int balance) {
        return requestDays <= balance;
    }
}
