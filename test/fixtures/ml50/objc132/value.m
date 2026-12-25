#import <Foundation/Foundation.h>
#include <stdio.h>
#include <inttypes.h>

_Static_assert(sizeof(NSInteger) == 8, "requires LP64");
static unsigned calls;
static unsigned releases;

@interface Standard : NSObject
- (NSInteger)value:(NSInteger)x;
@end

@implementation Standard
- (NSInteger)value:(NSInteger)x {
    ++calls;
    return x;
}
- (void)dealloc {
    ++releases;
}
@end

@interface Premium : Standard
@end

@implementation Premium
- (NSInteger)value:(NSInteger)x {
    ++calls;
    return x == NSIntegerMax ? x : x + 1;
}
@end

static void observe(int tag, NSInteger x) {
    calls = releases = 0;
    __weak Standard *weakRef = nil;
    NSInteger result;
    int alive;
    @autoreleasepool {
        __attribute__((objc_precise_lifetime)) Standard *owner = nil;
        if (tag == 1) owner = [[Standard alloc] init];
        if (tag == 2) owner = [[Premium alloc] init];
        weakRef = owner;
        result = [owner value:x];
        alive = weakRef != nil;
    }
    printf("%ld %u %d %u %d\n", (long)result, calls, alive, releases, weakRef == nil);
}

int main(void) {
    int tag;
    int64_t x;
    while (scanf("%d %" SCNd64, &tag, &x) == 2) {
        if (tag < 0 || tag > 2) return 2;
        observe(tag, (NSInteger)x);
    }
    return feof(stdin) ? 0 : 1;
}
