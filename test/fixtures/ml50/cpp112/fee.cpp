struct Order { unsigned char qty; unsigned char unit; bool business; };
struct Guard {
    int& trace;
    int tag;
    ~Guard() { trace = trace * 10 + tag; }
};
int price(int x) { return x + (x >= 500 ? 3 : 5); }
int price(unsigned x) { return static_cast<int>(x) + 7; }
int fee(Order order, int& trace, int& caught) {
    Guard outer{trace, 1};
    try {
        Guard inner{trace, 2};
        if (order.qty == 0) throw 9;
        int base = order.qty * order.unit;
        return order.business ? price(static_cast<unsigned>(base)) : price(base);
    } catch (int code) {
        caught = trace;
        return -code;
    }
}
