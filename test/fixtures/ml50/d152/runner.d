module runner;
import invoice : Invoice;
import std.stdio : writeln;

static assert(uint.sizeof == 4 && size_t.sizeof == 8);

void main() {
    const(uint)[] values = [0u, 1u, 2u, 2147483647u, 2147483648u, uint.max - 1u, uint.max];
    foreach (base; values) {
        foreach (mid; values) {
            const(uint)[] items = [0u, mid, 1u, uint.max];
            auto bill = Invoice(base, items);
            foreach (lo; 0 .. 6) {
                foreach (hi; 0 .. 6) {
                    try {
                        const result = bill.quote(lo, hi);
                        writeln("ok ", result);
                    } catch (Exception e) {
                        if (e.msg != "range" && e.msg != "overflow") throw e;
                        writeln(e.msg);
                    }
                }
            }
        }
    }
}
