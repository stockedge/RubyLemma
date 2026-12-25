#include <iostream>

int main() {
    int value = (6 * 7) - 0;
    std::cout << (value == 42 ? "ML50_OK" : "ML50_BAD") << '\n';
    return value == 42 ? 0 : 1;
}
