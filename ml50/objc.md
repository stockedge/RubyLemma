# Objective-C value dispatch (#132)

The target is Apple Clang with Foundation and ARC on LP64 macOS.
See [Apple's object messaging guide](https://developer.apple.com/library/archive/documentation/Cocoa/Conceptual/ProgrammingWithObjectiveC/WorkingwithObjects/WorkingwithObjects.html)
and [Clang's ARC specification](https://clang.llvm.org/docs/AutomaticReferenceCounting.html).
The fixture statically requires an eight-byte NSInteger. Only the reviewed
source digest is accepted. The profile excludes arbitrary selectors,
swizzling, custom memory management and concurrent mutation.

For each input observe the integer result, method entry count, weak
reference liveness inside the autorelease pool, destructor count and
whether the weak reference is nil after the pool drains. A nil receiver
returns zero without method entry. Standard returns its argument.
Premium increments the argument except at NSIntegerMax, where it
saturates. The precise lifetime attribute keeps the strong owner live
through the observation inside the pool.

Run `lake build ML50.ObjC` and `ruby test/ml50_objc_test.rb` to check
the model and its boundary cases. `ruby tools/ml50_objc.rb --model-only`
records the 768 comparisons with the integer rule, six guard inputs,
the emitted module and the Lean declarations. The model describes one
strong owner's final release and zeroing of a weak reference. It does
not prove compiler ARC transformations or native lifetime behavior.

The macOS job runs `ruby tools/ml50_objc.rb` with the installed Xcode
command-line tools. It records compiler and SDK versions, inspects the
Clang AST, compiles both sources at -O0 and -O2 with -fobjc-arc and
replays eight mutations. The native path still requires a successful
macOS run. The compiler version is recorded dynamically and has not yet
been pinned. A model-only pass cannot credit the native conditions.
