#include <stdio.h>
int approve(int days) { return days <= 500; }
int main(void) { printf("%d\n", approve(500)); return 0; }
