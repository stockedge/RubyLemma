struct Packet { unsigned char bytes[4]; };

unsigned long long lookup(struct Packet data, int i, unsigned char delta, int offset, unsigned seed) {
    if (i < 0 || i >= 4) return 4294967296ULL;
    int sum = data.bytes[i] + delta;
    if (offset > 2147483647 - sum) return 4294967297ULL;
    return seed + (unsigned)(offset + sum);
}
