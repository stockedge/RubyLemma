#include <stdio.h>
#include <stdlib.h>

int main(void) {
  int *p = malloc(4 * sizeof(int));
  if (p == NULL) return 2;
  for (int i = 0; i <= 4; ++i) {
    p[i] = i;
  }
  printf("%d\n", p[0]);
  free(p);
  return 0;
}
