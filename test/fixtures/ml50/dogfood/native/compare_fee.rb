# frozen_string_literal: true

require "digest"
require "fiddle"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"

SOURCE = File.join(__dir__, "fee.c")
consumer = File.expand_path("../ruby", __dir__)
inputs = (0..3).to_a.product((0..751).to_a)
request = JSON.generate(inputs)
run = lambda do |binary, script|
  out, err, status = Open3.capture3(binary, File.join(consumer, script), stdin_data: request)
  abort "#{script} failed: #{err}" unless status.success?
  rows = JSON.parse(out)
  abort "#{script}: missing or reordered inputs" unless rows.map { |row| row.take(2) } == inputs
  rows
end
expected = run.call(ENV.fetch("PYTHON_BIN", "python3"), "oracle.py")
actual = run.call(RbConfig.ruby, "run_policy.rb")
mismatch = actual.each_index.find { |i| actual[i] != expected[i] }
abort "Ruby policy mismatch at #{inputs[mismatch].inspect}" if mismatch

compiler = ENV.fetch("CC", Gem.win_platform? ? "gcc.exe" : "gcc")
unless File.absolute_path?(compiler)
  compiler = ENV.fetch("PATH").split(File::PATH_SEPARATOR).map { |dir| File.join(dir, compiler) }
                .find { |path| File.file?(path) && File.executable?(path) }
end
abort "Set CC to the full path of GCC" unless compiler
target, target_err, target_status = Open3.capture3(compiler, "-dumpmachine")
abort target_err unless target_status.success?
flags = ["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-shared"]
flags << "-fPIC" unless target.match?(/mingw|windows/i)
flags << "-Wl,--no-insert-timestamp,--image-base,0x180000000" if target.match?(/mingw|windows/i)
version, version_err, version_status = Open3.capture3(compiler, "--version")
abort version_err unless version_status.success?

Dir.mktmpdir("ml50-fee-abi-") do |dir|
  library = File.join(dir, RbConfig::CONFIG.fetch("host_os").match?(/mingw|mswin/i) ? "fee.dll" : "libfee.so")
  command = [compiler, *flags, SOURCE, "-o", library]
  build_out, build_err, build_status = Open3.capture3(*command)
  abort "compiler exit #{build_status.exitstatus}: #{build_out}\n#{build_err}" unless build_status.success?
  objdump = ENV.fetch("OBJDUMP", "objdump")
  dependencies_out, dependencies_err, dependencies_status = Open3.capture3(objdump, "-p", library)
  abort dependencies_err unless dependencies_status.success?
  dependencies = dependencies_out.lines.filter_map { |line| line[/(?:DLL Name:|NEEDED)\s*(\S+)/, 1] }

  handle = Fiddle.dlopen(library)
  begin
    function = Fiddle::Function.new(handle["ml50_fee_v1"], [Fiddle::TYPE_UINT, Fiddle::TYPE_VOIDP], Fiddle::TYPE_INT)
    value = Fiddle::Pointer.malloc(4, Fiddle::RUBY_FREE)

    invoke = lambda do |amount|
      value[0, 4] = [0xA5A5A5A5].pack("L")
      status = function.call(amount, value)
      [status, value[0, 4].unpack1("L")]
    end

    boundary = []
    actual.each do |role, amount, allowed, approved, fee, net|
      status, result = invoke.call(amount)
      if amount == 751
        abort "Ruby 751 contract changed" unless [allowed, approved, fee, net] == [0, 0, 78, 0]
        abort "native 751 must reject without writing" unless status == 1 && result == 0xA5A5A5A5
        boundary << { role: role, ruby_fee: fee, ruby_net: net, native_status: status }
      elsif status != 0 || result != fee
        abort "common-domain mismatch: role=#{role} amount=#{amount} status=#{status} native=#{result} ruby=#{fee}"
      end
    end
    abort "uint32 maximum must be rejected" unless invoke.call(0xFFFFFFFF) == [1, 0xA5A5A5A5]
    null_statuses = [0, 751, 0xFFFFFFFF].map do |amount|
      [amount, function.call(amount, Fiddle::Pointer.new(0))]
    end
  ensure
    handle.close
  end

  bad_null = null_statuses.find { |_amount, status| !status.eql?(2) }
  abort "NULL must return null error at amount=#{bad_null.first}" if bad_null

  puts JSON.generate(
    status: "compared",
    abi: "C11; ml50_fee_v1(uint32_t, uint32_t*); int32_t status 0/1/2",
    target: target.strip,
    compiler: version.lines.first.strip,
    compile_flags: flags,
    compiler_sha256: Digest::SHA256.file(compiler).hexdigest,
    input_sha256: Digest::SHA256.hexdigest(request),
    oracle_sha256: Digest::SHA256.file(File.join(consumer, "oracle.py")).hexdigest,
    source_sha256: Digest::SHA256.file(SOURCE).hexdigest,
    shared_library_sha256: Digest::SHA256.file(library).hexdigest,
    exported_symbol: "ml50_fee_v1",
    linked_dependencies: dependencies,
    dependency_list_sha256: Digest::SHA256.hexdigest(JSON.generate(dependencies.sort)),
    ruby_contract: "#95", native_contract: "#191 W191.1",
    ruby_oracle_pairs: actual.length, common_domain_pairs: actual.length - boundary.length,
    incompatible_751: boundary,
    null_pointer_status: null_statuses.first.last,
    null_pointer_statuses: null_statuses
  )
end
