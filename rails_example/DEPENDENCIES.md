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
