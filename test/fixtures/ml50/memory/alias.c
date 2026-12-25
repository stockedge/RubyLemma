#include <stdio.h>
#include <stdlib.h>

static int *allocate(void) {
#ifdef __cplusplus
    return new int[2];
#else
    return malloc(2 * sizeof(int));
#endif
}

static void release(int *p) {
#ifdef __cplusplus
    delete[] p;
#else
    free(p);
#endif
}

int main(void) {
    int *p = allocate();
    if (!p) return 1;
    int *alias = p + 1;
    *alias = 37;
    printf("%d\n", p[1]);
    release(p);
    int *q = allocate();
    if (!q) return 1;
    q[0] = 91;
    printf("%d\n", q[0]);
    release(q);
    return 0;
}
