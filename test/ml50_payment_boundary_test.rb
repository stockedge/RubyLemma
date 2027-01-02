# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "open3"
require "rbconfig"
require_relative "../tools/ml50_payment_recheck"

class ML50PaymentBoundaryTest < Minitest::Test
  ROOT = File.expand_path("fixtures/ml50/dogfood", __dir__)
  RAILS_SERVICE = File.expand_path("fixtures/extraction_candidates/neutral_rails_app/app/services/fee_service.rb", __dir__)
  DOMAIN = (0..3).to_a.product((0..751).to_a).freeze
  PYTHON = ENV.fetch("ML50_DOGFOOD_PYTHON", "python3")
  SENTINEL = 0xA5A5A5A5

  # The optional private runner gives each invocation a fresh parent.
  def workspace(name, &block)
    parent = ENV["ML50_BOUNDARY_EVIDENCE"]
    return Dir.mktmpdir(&block) unless parent

    dir = File.join(parent, name)
    Dir.mkdir(dir, 0o700)
    yield dir
    # Bind the saved files to the invocation that completed the assertions.
    files = Dir.glob("**/*", base: dir).select { |file| File.file?(File.join(dir, file)) }
    hashes = files.to_h { |file| [file, Digest::SHA256.file(File.join(dir, file)).hexdigest] }
    puts "\nworkspace #{name} #{Digest::SHA256.hexdigest(JSON.generate(hashes.sort))}"
  end

  def observe(script, *args, inputs:)
    out, err, status = Open3.capture3(PYTHON, File.join(ROOT, script), *args, stdin_data: JSON.generate(inputs))
    assert status.success?, err
    PaymentRecheck.parse(out)
  end

  # Use the very same build as ctypes, including both deliberately broken builds.
  def fiddle_calls(library)
    require "fiddle"
    digest = Digest::SHA256.file(library).hexdigest
    handle = Fiddle.dlopen(library)
    begin
      fee = Fiddle::Function.new(handle["ml50_fee_v1"], [Fiddle::TYPE_UINT, Fiddle::TYPE_VOIDP], Fiddle::TYPE_INT)
      output = Fiddle::Pointer.malloc(4, Fiddle::RUBY_FREE)
      calls = DOMAIN.map do |_role, amount|
        output[0, 4] = [SENTINEL].pack("L")
        status = fee.call(amount, output)
        [amount, status, output[0, 4].unpack1("L")]
      end
      calls << [nil, fee.call(0, Fiddle::Pointer.new(0)), nil]
    ensure
      handle.close
    end
    assert_equal digest, Digest::SHA256.file(library).hexdigest
    { "library_sha256" => digest, "calls" => calls }
  end

  def native_calls(dir, source)
    library = File.join(dir, Gem.win_platform? ? "fee.dll" : "fee.so")
    flags = %w[-std=c11 -O2 -shared -Wall -Werror]
    flags << "-fPIC" unless Gem.win_platform?
    command = [ENV.fetch("CC", "gcc"), *flags, source, "-o", library]
    out, err, status = Open3.capture3(*command, binmode: true)
    if ENV["ML50_BOUNDARY_EVIDENCE"]
      File.binwrite(File.join(dir, "compile.stdout"), out)
      File.binwrite(File.join(dir, "compile.stderr"), err)
      File.open(File.join(dir, "compile.json"), "wbx") do |file|
        file.write(JSON.generate(command: command, exit: status.exitstatus, source_sha256: Digest::SHA256.file(source).hexdigest))
      end
    end
    assert status.success?, err
    result = observe("native/call_fee.py", library, inputs: DOMAIN.map(&:last))
    assert_equal Digest::SHA256.file(library).hexdigest, result.fetch("library_sha256")
    ruby_result = fiddle_calls(library)
    assert_equal result.fetch("library_sha256"), ruby_result.fetch("library_sha256")
    assert_equal result.fetch("calls").size, ruby_result.fetch("calls").size
    ruby_result.fetch("calls").each_with_index do |call, index|
      assert_equal result.fetch("calls").fetch(index), call, "ctypes vs Fiddle at call #{index}"
    end
    if ENV["ML50_BOUNDARY_EVIDENCE"]
      File.open(File.join(dir, "native.json"), "wbx") do |file|
        file.write(JSON.generate(observer: [PYTHON, "native/call_fee.py"], observations: result,
                                 fiddle: { ruby: RUBY_DESCRIPTION, version: Fiddle::VERSION, observations: ruby_result }))
      end
    end
    calls = result.fetch("calls")
    assert_equal [nil, 2, nil], calls.pop
    assert_equal DOMAIN.size, calls.size
    assert calls.all? { |call| call.is_a?(Array) && call.size == 3 && call.all?(Integer) }
    assert_equal DOMAIN.map(&:last), calls.map(&:first)
    calls
  end

  def differences(rows, calls)
    DOMAIN.each_index.filter_map do |index|
      role, amount = DOMAIN.fetch(index)
      row = rows.fetch(index)
      expected = amount == 751 ? [amount, 1, SENTINEL] : [amount, 0, row.fetch(4)]
      [role, amount] unless calls.fetch(index).eql?(expected)
    end
  end

  def rails_native_quote(library, inputs, script: File.join(ROOT, "rails_payment.rb"))
    out, err, status = Open3.capture3(RbConfig.ruby, script, "--native-quote", RAILS_SERVICE, library,
                                     stdin_data: JSON.generate(inputs))
    [status, out, err]
  end

  def test_ruby_rails_native_binding_w95_7_against_w191_1
    workspace("ruby-rails") do |dir|
      library = File.join(dir, Gem.win_platform? ? "fee.dll" : "fee.so")
      native_calls(dir, File.join(ROOT, "native/fee.c"))
      assert File.file?(library)
      expected_path = File.realpath(library).tr("\\", "/")
      expected_sha = Digest::SHA256.file(library).hexdigest

      status, out, err = rails_native_quote(library, DOMAIN)
      assert status.success?, err
      report = JSON.parse(out)
      rows = report.fetch("decisions")
      oracle = observe("ruby/oracle.py", inputs: DOMAIN)
      assert_equal oracle, rows
      assert report.fetch("rejections").eql?([422] * 7)
      assert_equal (0..3).map { |role| [role, 751, 0, 0, 78, 0] }, rows.select { |row| row[1] == 751 }
      native = report.fetch("native")
      assert_equal expected_path, native.fetch("library_path")
      assert_equal expected_path, native.fetch("loaded_module_path")
      assert_equal expected_sha, native.fetch("library_sha256")
      assert_equal expected_sha, native.fetch("loaded_module_sha256")
      expected_events = DOMAIN.map do |role, amount|
        event = [role, amount, "allowed?", "approved?", "quote_fee", "observe"]
        event << "fee" if amount == 751
        event << "net"
      end
      assert_equal expected_events, report.fetch("method_events")
      expected_calls = DOMAIN.map do |role, amount|
        fee = amount.div(10) + (amount < 375 ? 5 : 3)
        amount == 751 ? [role, amount, 1, SENTINEL] : [role, amount, 0, fee]
      end
      assert_equal expected_calls, native.fetch("calls")
      assert_equal 0, report.dig("database", "changes")
      assert_empty report.dig("database", "statements")
      if ENV["ML50_BOUNDARY_EVIDENCE"]
        File.open(File.join(dir, "rails.json"), "wbx") { |file| file.write(JSON.generate(report)) }
        File.open(File.join(dir, "oracle.json"), "wbx") { |file| file.write(JSON.generate(oracle)) }
      end

      # A different loaded library with a changed fee threshold must create a native witness.
      mutant_source = File.join(dir, "wrong-library.c")
      mutant_library = File.join(dir, Gem.win_platform? ? "wrong-fee.dll" : "wrong-fee.so")
      File.write(mutant_source, File.read(File.join(ROOT, "native/fee.c")).sub("< 375U", "<= 375U"))
      flags = %w[-std=c11 -O2 -shared -Wall -Werror]
      flags << "-fPIC" unless Gem.win_platform?
      _, compile_err, compile_status = Open3.capture3(ENV.fetch("CC", "gcc"), *flags, mutant_source, "-o", mutant_library)
      assert compile_status.success?, compile_err
      mutant_status, mutant_out, mutant_err = rails_native_quote(mutant_library, [[2, 375]])
      assert mutant_status.success?, mutant_err
      mutant_report = JSON.parse(mutant_out)
      assert_equal [2, 375, 1, 1, 42, 417], mutant_report.fetch("decisions").fetch(0)
      assert_equal Digest::SHA256.file(mutant_library).hexdigest, mutant_report.dig("native", "loaded_module_sha256")
      assert_equal File.realpath(mutant_library).tr("\\", "/"), mutant_report.dig("native", "loaded_module_path")

      # A renamed symbol must fail at the consumer load boundary.
      renamed_source = File.join(dir, "wrong-symbol.c")
      renamed_library = File.join(dir, Gem.win_platform? ? "wrong-symbol.dll" : "wrong-symbol.so")
      File.write(renamed_source, File.read(File.join(ROOT, "native/fee.c")).gsub("ml50_fee_v1", "ml50_fee_v2"))
      _, compile_err, compile_status = Open3.capture3(ENV.fetch("CC", "gcc"), *flags, renamed_source, "-o", renamed_library)
      assert compile_status.success?, compile_err
      symbol_status, symbol_out, symbol_err = rails_native_quote(renamed_library, [[2, 375]])
      refute symbol_status.success?
      assert_empty symbol_out
      assert_match(/ml50_fee_v1/, symbol_err)

      # A byte string containing the ABI spelling is not an exported function.
      # Probe the same compiled artifact through Python ctypes and Ruby Fiddle.
      data_symbol_source = File.join(dir, "data-symbol.c")
      data_symbol_library = File.join(dir, Gem.win_platform? ? "data-symbol.dll" : "data-symbol.so")
      File.write(data_symbol_source, <<~C)
        #include <stdint.h>
        const char misleading_name[] = "ml50_fee_v1";
        int32_t ml50_fee_v2(uint32_t amount, uint32_t *fee_out) {
          (void)amount;
          (void)fee_out;
          return 2;
        }
      C
      _, compile_err, compile_status = Open3.capture3(ENV.fetch("CC", "gcc"), *flags, data_symbol_source, "-o", data_symbol_library)
      assert compile_status.success?, compile_err
      assert_includes File.binread(data_symbol_library), "ml50_fee_v1"
      python_out, python_err, python_status = Open3.capture3(
        PYTHON, File.join(ROOT, "native/call_fee.py"), data_symbol_library, stdin_data: "[]"
      )
      refute python_status.success?
      assert_empty python_out
      assert_match(/ml50_fee_v1/, python_err)
      data_symbol_handle = Fiddle.dlopen(data_symbol_library)
      begin
        assert_raises(Fiddle::DLError) { data_symbol_handle["ml50_fee_v1"] }
      ensure
        data_symbol_handle.close
      end

      # The non-native Rails quote path observes the library but does not consume its result.
      bypass_out, bypass_err, bypass_status = Open3.capture3(
        RbConfig.ruby, File.join(ROOT, "rails_payment.rb"), RAILS_SERVICE, library,
        stdin_data: JSON.generate([[2, 375]])
      )
      assert bypass_status.success?, bypass_err
      bypass_report = JSON.parse(bypass_out)
      assert_equal [2, 375, 1, 1, 40, 415], bypass_report.fetch("decisions").fetch(0)
      refute_includes bypass_report.fetch("method_events").flatten, "quote_fee"
      assert_equal [[2, 375, 0, 40]], bypass_report.dig("native", "calls")

      if ENV["ML50_BOUNDARY_EVIDENCE"]
        negative = {
          wrong_library: { sha256: Digest::SHA256.file(mutant_library).hexdigest,
                           loaded_module_path: mutant_report.dig("native", "loaded_module_path"),
                           loaded_module_sha256: mutant_report.dig("native", "loaded_module_sha256"),
                           observed: mutant_report.fetch("decisions").fetch(0), detected: mutant_report.fetch("decisions").fetch(0) != rows.fetch(2 * 752 + 375) },
          wrong_symbol: { exit: symbol_status.exitstatus, stdout_empty: symbol_out.empty?, missing_symbol: symbol_err.include?("ml50_fee_v1"),
                          sha256: Digest::SHA256.file(renamed_library).hexdigest },
          symbol_data_only: { exit: python_status.exitstatus, stdout_empty: python_out.empty?,
                              missing_symbol: python_err.include?("ml50_fee_v1"),
                              ruby_missing_symbol: true, has_name_bytes: File.binread(data_symbol_library).include?("ml50_fee_v1"),
                              sha256: Digest::SHA256.file(data_symbol_library).hexdigest },
          bypass: { quote_fee_called: bypass_report.fetch("method_events").flatten.include?("quote_fee"),
                    decision: bypass_report.fetch("decisions").fetch(0),
                    method_events: bypass_report.fetch("method_events").fetch(0).drop(2),
                    native_calls: bypass_report.dig("native", "calls").size }
        }
        File.open(File.join(dir, "negative.json"), "wbx") { |file| file.write(JSON.generate(negative)) }
      end
    end
  end

  %w[ruby rust python kotlin].each do |language|
    define_method("test_#{language}_payment_w95_2_against_w191_1") do
      workspace(language) do |dir|
        id = "W95.2.#{language}"
        packet = PaymentRecheck.execute(id, dir)
        assert_equal [id, language, "W95.7", "executed", 0],
                     packet.fetch_values("id", "language", "contract", "result", "exit")
        bytes = PaymentRecheck.read(File.dirname(packet.fetch("record")), "#{language}.json", packet.fetch("artifact_sha256"))
        rows = PaymentRecheck.parse(bytes).fetch("rows")
        assert rows.all? { |row| row.is_a?(Array) && row.size == 6 && row.all?(Integer) }
        assert_equal DOMAIN, rows.map { |row| row.take(2) }
        oracle = observe("ruby/oracle.py", inputs: DOMAIN)
        if ENV["ML50_BOUNDARY_EVIDENCE"]
          File.open(File.join(dir, "oracle.json"), "wbx") { |file| file.write(JSON.generate(oracle)) }
        end
        assert rows.eql?(oracle), "#{id} differs from the independent payment oracle"
        assert_equal (0..3).map { |role| [role, 751, 0, 0, 78, 0] }, rows.select { |row| row[1] == 751 }
        calls = native_calls(dir, File.join(ROOT, "native/fee.c"))
        assert_empty differences(rows, calls), "#{id} vs W191.1"
        assert_equal({ 0 => 3004, 1 => 4 }, calls.map { |call| call[1] }.tally)
      end
    end
  end

  def test_native_mutations_expose_shared_and_payment_only_boundaries
    rows = observe("ruby/oracle.py", inputs: DOMAIN)
    original = File.read(File.join(ROOT, "native/fee.c"))
    { "< 375U" => ["<= 375U", 375], "> 750U" => ["> 751U", 751] }.each do |before, (after, amount)|
      workspace("mutant-#{amount}") do |dir|
        source = File.join(dir, "mutant.c")
        assert_equal 1, original.scan(before).size
        File.write(source, original.sub(before, after))
        observed = differences(rows, native_calls(dir, source))
        assert_equal (0..3).map { |role| [role, amount] }, observed
        if ENV["ML50_BOUNDARY_EVIDENCE"]
          File.open(File.join(dir, "differences.json"), "wbx") { |file| file.write(JSON.generate(observed)) }
        end
      end
    end
  end
end
