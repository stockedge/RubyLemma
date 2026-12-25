public final class Main {
    public static void main(String[] args) {
        int value = (6 * 7) - 0;
        System.out.println(value == 42 ? "ML50_OK" : "ML50_BAD");
        if (value != 42) {
            System.exit(1);
        }
    }
}
