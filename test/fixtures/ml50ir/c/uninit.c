#include <stdio.h>
#include <stdlib.h>

int main(void) {
  int *p = malloc(sizeof(int));
  if (p == NULL) return 2;
  int value = *p;
  printf("%d\n", value);
  free(p);
  return 0;
}
