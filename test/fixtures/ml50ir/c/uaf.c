#include <stdio.h>
#include <stdlib.h>

int main(void) {
  int *p = malloc(sizeof(int));
  if (p == NULL) return 2;
  *p = 7;
  free(p);
  printf("%d\n", *p);
  return 0;
}
