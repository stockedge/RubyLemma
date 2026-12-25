import java.nio.charset.StandardCharsets;

class JavaOracle {
    static int calls;
    static boolean touch() { calls++; return true; }

    public static void main(String[] args) {
        int divisor = 0;
        int max = Integer.MAX_VALUE;
        String zero;
        try {
            zero = Integer.toString(1 / divisor);
        } catch (ArithmeticException ex) {
            zero = "div_by_zero";
        }
        boolean left = false;
        Integer missing = null;
        String json = """
            {"neg_lhs":%d,"neg_rhs":%d,"zero":"%s","max_plus_one":%d,"null":%s,
             "short_circuit":[%b,%d],"unicode":"%s"}
            """.formatted(-3 / 2, 3 / -2, zero, max + 1, missing,
                          left && touch(), calls, "猫".concat("🙂"));
        System.out.writeBytes(json.getBytes(StandardCharsets.UTF_8));
    }
}
