final class Policy {
    enum Role {
        MEMBER { int minimum() { return 3; } },
        REVIEWER { int minimum() { return 2; } };
        abstract int minimum();
    }
    record Request(Role role, String name, int points, int divisor, long balance) {}

    static String authorize(Request r) {
        if (r.name().length() < r.role().minimum()) return "deny";
        int score = (r.points() + 1) / r.divisor();
        long total = r.balance() + score;
        return (total >= 0 ? "allow " : "deny ") + score + " " + total;
    }
}
