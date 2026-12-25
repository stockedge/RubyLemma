# x86-64 range check (#129)

The instruction reference is the [Intel SDM, volume 2](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)
for ADD, CMP, SETcc, Jcc, MOV, MOVZX, XOR and RET. The source uses
[GNU as Intel syntax](https://sourceware.org/binutils/docs/as/i386_002dVariations.html)
without register prefixes, x86-64 Linux, System V AMD64 ABI.
GNU as 2.46 runs with `--64 --fatal-warnings`. Capstone 5.0.7 decodes
the 47 bytes of the .text section extracted by objcopy. The C11 driver
uses GCC with `-O2 -Wall -Wextra -Werror`. The separate ADD probe uses
`-mno-red-zone` to reserve stack space for PUSHFQ.

## Scope and observations

The frontend accepts only test/fixtures/ml50/assembly129/range.s after
newline normalization. It aligns 17 instruction spans (one-based, inclusive)
with decoded instruction offsets, checks branch destinations, and supplies
the two byte immediates to ML50.ExtendedIR.Assembly.Plan. The instruction
sequence, register allocation and memory layout are fixed. Other source
edits, symbols, addressing modes or control flow require separate review.

The caller passes a pointer to six writable bytes. The first two are
operands. The final four receive CF, OF, ZF and SF from the addition.
Consider the sum modulo 256. If its signed interpretation is below -32,
return 1. Otherwise, if the unsigned value exceeds 100, return 2.
Only a zero status stores the sum to byte zero. Byte one stays unchanged.
The driver also checks guard bytes immediately before and after the buffer.
The additional instruction probe captures the sum and CF, PF, AF, ZF,
SF and OF before any comparisons, including for rejected sums.

The Lean memory model rejects lists of lengths other than six. The native
routine assumes a valid pointer. No invalid pointer is passed to the CPU.
The reverse emitter requires a proof of equality with the checked plan.
The compiler, decoding, ABI, actual pointer validity and instruction
execution remain outside the kernel proofs.

## Reproduction

Run `lake build ML50` followed by `ruby tools/ml50_assembly.rb` on a clean
checkout. Use the ml50-assembly129 Docker build in ml50-profiles.yml with
ML50_ASSEMBLY_DOCKER=1, or install GCC, GNU binutils and Python 3 on
Ubuntu 26.04 x86-64. ML50_ASSEMBLY_PACKAGES selects the Linux directory
of the two deb files in adapters/ml50/assembly/packages.sha256 for
temporary extraction. The WSL default is .lake/asm129.

The harness enumerates all 65,536 byte pairs in lexicographic order.
Each line contains status, the first two final bytes and the four flags
in the order above, separated by spaces with LF termination. The separate
probe outputs the sum and six flags. The harness compares full outputs,
reassembles eight mutations twice and stores each first counterexample.
Run `ruby test/ml50_assembly_test.rb` for archived evidence checks.
