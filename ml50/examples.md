# ML50 boundary examples and epic inventory

Run from the repository root with Ruby 4, json-schema 6.2.1 and sqlite3 2.10.2.

```sh
ruby tools/ml50.rb check
ruby test/ml50_examples_test.rb
ruby tools/ml50_examples.rb --require ML50-L16 --markdown examples.md > examples.json
```

The runner reads the reviewed command list in `rails_formal/ml50/examples/examples.json`.
It executes repository code under the current account. Use a disposable checkout on a trusted runner.
Each original must print 1 for 500 days. Changing the inclusive comparison to an exclusive one
must print 0 in a fresh directory. An execution failure after a compatible version probe
fails the run. Missing or incompatible tools are blocked. Missing examples are unsupported.
Use comma-separated IDs with `--require` to fail on either outcome for mandatory rows.
The Ubuntu job in [ml50-examples.yml](../.github/workflows/ml50-examples.yml) sets its required list
and uploads both reports. Resolve version probes and commands on PATH unless noted below.

* Set ML50_EXAMPLE_GO to Go 1.23.12 and ML50_TSC_JS to the TypeScript 5.9.3 tsc script for side-by-side installs.
* On Windows, ML50_EXAMPLE_WSL=1 selects WSL for Python, Perl, x86-64 Linux assembly, Objective-C and Prolog.
  ML50_WSL_LLVM and ML50_WSL_SWI optionally point to extracted Ubuntu usr trees for LLVM 21 and SWI-Prolog.
* Visual Basic uses the .NET 8 SDK with language version 16.9. The reported version is the SDK.
  SQL uses the SQLite version linked to the Ruby gem. The probe checks a minimum version.
  Matching an exact dialect or proving a translation needs separate evidence.

The [local replay](../audit/ml50-examples-109.json) covers all 50 issue IDs and lists shared
conditions separately. The condition IDs refer to [the issue snapshot](github_conditions.json).
Counts measure inventory coverage. They do not certify completion. The runner validates generated
catalog files and refuses positive capability claims pending integration with authenticated release evidence.
The legacy toolchain snapshot remains historical. No example changes capability status.

The 19 blocked environments and 12 missing examples in this replay remain open for #109.
Hosted CI, authenticated release gates and the December language decision are outstanding.
