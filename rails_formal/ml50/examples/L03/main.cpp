#include <iostream>
bool approve(int days) { return days <= 500; }
int main() { std::cout << approve(500) << std::endl; }
