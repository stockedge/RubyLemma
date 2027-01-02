# frozen_string_literal: true

require "fileutils"
require "open3"
require "rbconfig"
require "rubygems/package"

module LocalGemDependencies
  module_function

  # Stage the installed runtime dependency closure of a built gem into a local
  # repository so `gem install --local` can resolve dependencies with an
  # isolated GEM_HOME/GEM_PATH.
  def stage!(package:, local_repo:, env:)
    specification = Gem::Package.new(package).spec
    pending = specification.runtime_dependencies.dup
    seen = {}
    packages = []
    until pending.empty?
      dependency = pending.shift
      next if seen[dependency.name]

      installed = Gem::Specification.find_all_by_name(dependency.name, dependency.requirement).min_by(&:version)
      raise "missing installed runtime dependency #{dependency}" unless installed
      raise "runtime dependency package cache missing for #{installed.full_name}" unless installed.cache_file && File.file?(installed.cache_file)

      packages << installed.cache_file
      pending.concat(installed.runtime_dependencies)
      seen[dependency.name] = true
    end

    FileUtils.mkdir_p(local_repo)
    packages.each { |path| FileUtils.cp(path, local_repo) }
    out, err, status = Open3.capture3(env, RbConfig.ruby, "-S", "gem", "generate_index", "--directory", local_repo)
    { packages: packages, stdout: out, stderr: err, status: status }
  end

  def install!(package:, gem_home:, bindir:, local_repo:, env:)
    Open3.capture3(env, RbConfig.ruby, "-S", "gem", "install", "--local", "--no-document",
                   "--install-dir", gem_home, "--bindir", bindir, package, chdir: local_repo)
  end

  # Prefer a caller-selected executable, then the repo's vendored platform
  # shim, then PATH lookup by the command runner.
  def quint_executable(root)
    configured = ENV["QUINT_BIN"].to_s
    return configured unless configured.empty?

    candidates = %w[quint.cmd quint].map { |name| File.join(root, "tools/quint/node_modules/.bin", name) }
    candidates.find { |path| File.file?(path) } || "quint"
  end
end
