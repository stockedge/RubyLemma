# frozen_string_literal: true

# Run on the provisioned importer legs, outside the Rails bundle.
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"

root = File.expand_path("..", __dir__)
leg = ARGV.fetch(0)
Dir.mktmpdir("importer-compatibility") do |dir|
  %w[tools/check_importer_toolchain.rb tools/toolchain_compatibility.json rails_example/Gemfile.lock].each do |path|
    dest = File.join(dir, path)
    FileUtils.mkdir_p(File.dirname(dest))
    FileUtils.cp(File.join(root, path), dest)
  end
  check = lambda do |expected|
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, "tools/check_importer_toolchain.rb", leg, chdir: dir)
    if expected
      raise "unexpected gate outcome: #{stdout} #{stderr}" unless !status.success? && stderr.include?(expected)
    else
      raise stderr unless status.success? && JSON.parse(stdout).fetch("ruby") == RUBY_VERSION
    end
  end
  check.call(nil)
  lock = File.join(dir, "rails_example/Gemfile.lock")
  original = File.binread(lock)
  File.binwrite(lock, "# drift\n" + original)
  check.call("working lockfile changed")
  File.binwrite(lock, original)
  path = File.join(dir, "tools/toolchain_compatibility.json")
  %w[rbs prism].each do |name|
    manifest = JSON.parse(File.read(File.join(root, "tools/toolchain_compatibility.json")))
    manifest.fetch("ruby").find { |r| r["version"] == leg }[name] = "0.0.0"
    File.write(path, JSON.generate(manifest))
    check.call("resolved {")
  end
  puts "CRuby #{RUBY_VERSION}: valid matrix, lock drift, RBS drift and Prism drift checked"
end
