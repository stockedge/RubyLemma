# Rails sample dependency set

The Rails integration sample uses these Gemfile constraints:

- Rails `~> 8.0.5`
- sqlite3 `~> 2.6.0`
- rspec-rails `~> 8.0.4`

The declared bundle was installed into an isolated local bundle at
`/private/tmp/lean-ruby-rails-bundle` and used with Ruby 3.4.5 on 2026-12-04. The
database-backed request test, source RSpec suite, and RSpec-to-Quint-to-Rails
replays pass with that bundle. The installed bundle is outside this repository;
CI installs the declared dependencies in its own environment. `Gemfile.lock`
records the resolved graph for repeatable local runs and is included with this
sample.

The checked-in lock resolves Rails/Action Pack 8.0.5.2, `rspec-rails` 8.0.4,
and `sqlite3` 2.6.2. It currently records macOS platforms only. The CI runner
is Linux, so the workflow adds `x86_64-linux` to the lock before installing.
This adds the target platform to the existing locked graph; it is not a
floating `bundle update`. Keep this step until the lockfile can be regenerated
with both Linux and macOS platforms in a network-enabled Bundler environment
and the resulting lock diff is reviewed.

`rails_example/test/action_pack_test.rb` runs under this same Gemfile and lock.
It must not install a separate Action Pack version, because that would test a
different runtime dependency graph from the Rails 8 bundle.

To run the database-backed request test after installing dependencies:

```sh
cd rails_example
local_platform="$(ruby -rrubygems -e 'print Gem::Platform.local')"
BUNDLE_GEMFILE=Gemfile bundle lock --add-platform "$local_platform"
BUNDLE_GEMFILE=Gemfile bundle install
BUNDLE_GEMFILE=Gemfile bundle exec ruby test/active_record_request_test.rb
BUNDLE_GEMFILE=Gemfile bundle exec rspec --require ./spec/rails_helper.rb spec/leave_approval_spec.rb spec/rails_leave_approval_spec.rb
```

The platform command is safe to repeat. CI runs it with `x86_64-linux` before
installing; local runs use the current RubyGems platform.

When running in a read-only checkout, point SQLite at a writable temporary file:

```sh
DATABASE_URL=sqlite3:/tmp/rails-example-test.sqlite3 \
  BUNDLE_GEMFILE=Gemfile bundle exec rspec --require ./spec/rails_helper.rb spec/leave_approval_spec.rb spec/rails_leave_approval_spec.rb
```

The RSpec helper supplies the small scenario DSL used by the RSpec-to-Quint extractor, but its
operations call the real Rails router and ActiveRecord models. It checks each observed SQL effect
sequence against the Lean-generated contract. CI runs these same source examples with RSpec as
well as extracting them into Quint, so the source scenarios, model tests, Rails responses, and SQL
effect traces are checked on separate paths.

## RF33.R4 generated request retries

From rails_example, use a fresh, disposable SQLite file. The test setup
deletes sample records between examples. Never point it at a shared database.

    RAILS_ENV=test DATABASE_URL=sqlite3:rf33-$$.sqlite3 bundle exec rspec spec/rails_leave_approval_spec.rb spec/request_idempotency_property_spec.rb --seed 33

The property spec generates 32 scenarios with a fixed generator seed of 33.
Each starts with one authorized request and sends two identical and two
conflicting retries in shuffled order. Key lengths include 1 and 64.
To replay one failure, run the RSpec example ID printed in the failure report.

Successful inserts and retries use the existing Lean-derived trace contract.
Conflicts are checked directly against HTTP 409, SQLite rollback, absence of
writes and persisted state. The successful-operation trace contract does not
cover rollback. The sample checks sequential requests only. This run does
not by itself certify the verification portfolio or concurrent behavior.

### Replay the same requests in Quint

From the repository root with the sample bundle installed, set QUINT_BIN to
the installed Quint executable (on Windows use the absolute path to
tools/quint/node_modules/.bin/quint.cmd). Run:

    ruby test/rf33_request_replay_test.rb --seed 33

The test starts RSpec with a fresh file-backed SQLite database. It passes
only the scenario boundaries, keys and requested days to the Quint template
in rails_example/quint/request_retries.qnt. The template alone has no calls.
For each of 160 operations it compares the ITF state with the live HTTP
status, stored key and days, audit count and leave usage. A temporary model
that accepts conflicting payloads must disagree on all 64 conflicts.

This is deterministic replay for one authorized owner and one key per
scenario. It does not explore concurrent schedules, multiple keys per
owner, or invalid requests. The Rails spec separately checks row identity,
SQL effects and rollback. A passing replay does not authorize a strict
portfolio verdict.
