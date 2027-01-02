# frozen_string_literal: true

require "fileutils"
require "open3"
require "tmpdir"

module RailsFormal
  # Builds one packaged Lean module from source into a private temporary path
  # before a generated certificate imports it. No repository or Gem tree is
  # modified, and a failed compiler run remains an unknown certificate.
  module ProofModuleCompiler
    module_function

    def with_lean_path(root:, module_name:)
      root = File.expand_path(root)
      relative = module_name.tr(".", File::SEPARATOR)
      source = File.join(root, "#{relative}.lean")
      raise ArgumentError, "proof module source is missing" unless File.file?(source)

      Dir.mktmpdir("rubylemma-lean-module-") do |build_root|
        object = File.join(build_root, "#{relative}.olean")
        FileUtils.mkdir_p(File.dirname(object))
        stdout, stderr, status = Open3.capture3(
          { "LEAN_PATH" => ENV["LEAN_PATH"] }, "lean", "-R", root, "-o", object, source, chdir: root
        )
        unless status.success? && File.file?(object)
          diagnostic = (stdout + stderr).gsub(root, "<package-root>")[0, 1500]
          raise "proof module compilation failed (exit #{status.exitstatus}): #{diagnostic}"
        end

        build_lib = File.join(root, ".lake", "build", "lib", "lean")
        vendor_lib = File.join(root, "vendor", "ruby-lean", "ruby-lean", ".lake", "build", "lib", "lean")
        sysroot, sysroot_status = Open3.capture2("lean", "--print-libdir", chdir: root)
        raise "Lean sysroot lookup failed" unless sysroot_status.success?

        entries = [build_root, build_lib, vendor_lib, sysroot.strip, ENV["LEAN_PATH"]]
          .compact
          .map(&:to_s)
          .reject(&:empty?)
          .uniq
        yield({ "LEAN_PATH" => entries.join(File::PATH_SEPARATOR) }, root)
      end
    end
  end
end
