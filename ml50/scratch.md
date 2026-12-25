# Scratch score and broadcast profile (#121)

The reference is the [Scratch 3 VM](https://github.com/scratchfoundation/scratch-vm)
and its [5.0.300 web distribution](https://registry.npmjs.org/scratch-vm/5.0.300).
The runner checks the SHA-256 of the actual web bundle before executing
it in headless Chrome with an isolated temporary profile. No extensions,
renderer, network services or external assets participate in scoring.

The accepted source is the reviewed [SB3 project JSON](../test/fixtures/ml50/scratch121/project.json).
The frontend checks the normalized source hash before extracting the 12
blocks with their inputs, fields, parent, successor, result type and
zero-based half-open ASCII spans. It lowers the score list and threshold
to a fixed two-script plan. Unknown blocks, graph edits and unresolved
references require a new review. The generated project has distinct block
IDs and positions. The test covers JSON project loading, excluding archive
packaging and visual assets.

## Contract

Each green flag starts with score, verdict and completion set to zero.
The input is a pair of a scalar and a string index. Exhaust all 90 scalar
values and 11 indices in seed-121 order. Keep numbers, numeric strings and
booleans distinct. Numbers and their canonical decimal spellings range
from -20 to 20. Additional strings cover blank input, whitespace, junk,
leading zeros, hexadecimal and an explicit plus sign.

1. Add the numeric value of the input to the selected item of the string
   list 4, -2, 8. Indexing starts at one. The input 2.9 selects item two,
   last selects item three, and invalid indices contribute zero.
2. Broadcast judge and wait. The receiver waits zero seconds, yielding
   at the redraw boundary. The first step leaves two threads active,
   with verdict and completion still zero.
3. On step two, score greater than ten sets verdict to one. All other
   scores yield minus one. The sender then sets completion to one.
   No threads remain. Steps three and four must preserve that state.

The driver calls runtime._step manually with a 1000 ms scheduling interval
and no automatic timer. Each trace records score, verdict, completion and
thread count. Seven out-of-domain inputs test the generated host guard.
Eight mutated graphs must disagree and reproduce in a second browser
profile. Dropping the wait changes only the intermediate observation.

## Replay

Use Python 3.12, Ruby, the project Lean toolchain and Google Chrome.
ML50_CHROME can specify its executable. The CI workflow verifies the
tarball SHA-512 before extraction. For a local replay the runner also
checks the bundle hash before loading it.

```sh
mkdir -p .lake/scratch121
curl -fsSL https://registry.npmjs.org/scratch-vm/-/scratch-vm-5.0.300.tgz -o .lake/scratch121/vm.tgz
tar -xzf .lake/scratch121/vm.tgz -C .lake/scratch121 package/dist/web/scratch-vm.js
lake build ML50
ruby tools/ml50_scratch.rb > .lake/scratch121-report.json
ruby test/ml50_scratch_test.rb
```

Lean proves local list, coercion, wait, threshold and quiescence properties.
The model maps typed inputs to their wire spellings and represents the
two-script schedule as phases. The frontend, emitter, host guard, actual
thread scheduling and browser are outside the kernel proof. Random indices,
additional receivers, clones and arbitrary Scratch programs are outside
the contract.
