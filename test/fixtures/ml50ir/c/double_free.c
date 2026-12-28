#include <stdlib.h>

int main(void) {
  int *p = malloc(sizeof(int));
  if (p == NULL) return 2;
  free(p);
  free(p);
  return 0;
}
