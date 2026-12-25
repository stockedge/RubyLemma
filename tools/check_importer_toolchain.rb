# frozen_string_literal: true

require "json"
require "digest"

root = File.expand_path("..", __dir__)
manifest = JSON.parse(File.read(File.join(root, "tools/toolchain_compatibility.json")))
version = ARGV.fetch(0)
leg = manifest.fetch("ruby").find { |item| item.fetch("version") == version && item.fetch("supported") }
abort "unsupported matrix leg #{version}" unless leg
unless RUBY_ENGINE == "ruby" && (RUBY_VERSION == version || RUBY_VERSION.start_with?(version + "."))
  abort "expected CRuby #{version}, got #{RUBY_DESCRIPTION}"
end

gem "bundler", "= #{manifest.fetch('bundler')}"
require "bundler"
require "prism"
require "rbs"
resolved = { "bundler" => Bundler::VERSION, "prism" => Prism::VERSION, "rbs" => RBS::VERSION }
expected = leg.slice("prism", "rbs").merge("bundler" => manifest.fetch("bundler"))
abort "resolved #{resolved.inspect}, expected #{expected.inspect}" unless resolved == expected
lock = File.binread(File.join(root, "rails_example/Gemfile.lock")).gsub("\r\n", "\n")
abort "wrong locked Bundler" unless lock.end_with?("BUNDLED WITH\n   #{Bundler::VERSION}\n")
digest = Digest::SHA256.hexdigest(lock)
abort "working lockfile changed" unless digest == manifest.fetch("rails_lockfile_sha256")
puts JSON.generate(resolved.merge("ruby" => RUBY_VERSION, "lockfile_sha256" => digest))
