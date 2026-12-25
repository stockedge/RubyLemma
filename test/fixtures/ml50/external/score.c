_Static_assert(sizeof(unsigned) * __CHAR_BIT__ == 32, "requires 32-bit unsigned");
unsigned score(unsigned x, unsigned y) {
    return (x * 13u + y) ^ 37u;
}
