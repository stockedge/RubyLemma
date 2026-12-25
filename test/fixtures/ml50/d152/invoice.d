module invoice;

struct Invoice {
    uint base;
    const(uint)[] items;

    uint quote(size_t lo, size_t hi) const @safe {
        if (lo > hi || hi > items.length)
            throw new Exception("range");
        uint amount = base;
        foreach (x; items[lo .. hi]) {
            uint next = amount + x;
            if (next < amount)
                throw new Exception("overflow");
            amount = next;
        }
        return amount;
    }
}
