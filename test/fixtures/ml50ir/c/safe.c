#include <stdio.h>
#include <stdlib.h>

int main(void) {
  int *p = malloc(sizeof(int));
  if (p == NULL) return 2;
  *p = 7;
  int value = *p;
  free(p);
  printf("%d\n", value);
  return 0;
}
