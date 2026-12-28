# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50ir/common"
require_relative "../lib/ml50ir/memory"

class Ml50irMemoryTest < Minitest::Test
  ROOT = ML50IR::ROOT
  FIXTURES = File.join(ROOT, "test", "fixtures", "ml50ir")

  def setup
    @cases = ML50IR.read_json(File.join(FIXTURES, "memory_cases.json"))
  end

  def test_reference_cases_match_expected_classification
    @cases.fetch("cases").each do |entry|
      observed = ML50IR::Memory.run_case(entry)
      expected = entry.fetch("expected")
      assert_equal expected.fetch("status"), observed.fetch("status"),
                   "#{entry['id']}: #{observed.inspect}"
      assert_equal expected["ub"], observed["ub"], entry["id"] if expected["ub"]
      assert_equal expected["reason"], observed["reason"], entry["id"] if expected["reason"]
    end
  end

  def test_alias_relation_matches_expected
    @cases.fetch("alias").each do |entry|
      observed = ML50IR::Memory::Mem.new.alias?(*entry.fetch("args"))
      assert_equal entry.fetch("expected"), observed, entry["id"]
    end
  end

  def test_rust_borrow_model_is_separate_and_fails_closed
    @cases.fetch("rust").each do |entry|
      observed = ML50IR::Memory.public_send(entry.fetch("case"))
      refute observed["ok"], entry["id"]
      assert_equal entry.fetch("expected_ub"), observed.fetch("ub"), entry["id"]
    end

    assert_equal "c-pointer", ML50IR::Memory.profile_kind(ML50IR::Memory::C_PROFILE)
    assert_equal "rust-borrow", ML50IR::Memory.profile_kind(ML50IR::Memory::RUST_PROFILE)
    refute_equal ML50IR::Memory.profile_kind(ML50IR::Memory::C_PROFILE),
                 ML50IR::Memory.profile_kind(ML50IR::Memory::RUST_PROFILE)
    refute ML50IR::Memory::C_PROFILE.fetch("provenance_modeled")
    refute ML50IR::Memory::RUST_PROFILE.fetch("unsafe_modeled")
  end

  def test_unmodeled_operations_are_unsupported_not_success
    %w[realloc volatile_read atomic_cas foreign_call longjmp pointer_to_int pointer_arith].each do |op|
      result = ML50IR::Memory.op_support(op)
      assert_equal "unsupported", result.fetch("status"), op
      refute_empty result.fetch("reason")
    end
  end

  def test_successful_read_cannot_come_from_freed_oob_or_uninitialized_cell
    mem = ML50IR::Memory::Mem.new
    mem.alloc(1)
    mem.free(0)
    assert_equal "use_after_free", mem.read(0, 0).fetch("ub")

    fresh = ML50IR::Memory::Mem.new
    fresh.alloc(1)
    assert_equal "out_of_bounds", fresh.read(0, 1).fetch("ub")
    assert_equal "uninitialized_read", fresh.read(0, 0).fetch("ub")
    assert_equal "invalid_pointer", fresh.read(99, 0).fetch("ub")
  end

  def test_real_c_sanitizer_probes
    unless wsl_asan_available?
      skip "WSL gcc with AddressSanitizer is unavailable; native C probe is blocked"
    end

    _compile, safe = run_c_fixture("safe.c")
    assert safe.success?, safe.stderr
    assert_equal "7", safe.stdout.strip

    _compile, uaf = run_c_fixture("uaf.c")
    assert_includes uaf.stderr, "AddressSanitizer: heap-use-after-free"

    _compile, oob = run_c_fixture("oob.c")
    assert_includes oob.stderr, "AddressSanitizer: heap-buffer-overflow"

    _compile, double_free = run_c_fixture("double_free.c")
    assert_includes double_free.stderr, "attempting double-free"
  end

  def test_real_rust_borrow_check_probe
    unless rustc_available?
      skip "rustc is unavailable; native Rust probe is blocked"
    end

    ML50IR.with_tmpdir("ml50ir-rust-") do |dir|
      safe = File.join(FIXTURES, "rust", "safe_borrow.rs")
      exe = File.join(dir, "safe.exe")
      compile = ML50IR.run(["rustc", "--edition", "2021", safe, "-o", exe], timeout: 120, chdir: dir)
      assert compile.success?, compile.stderr
      run = ML50IR.run([exe], timeout: 30, chdir: dir)
      assert run.success?, run.stderr

      bad = File.join(FIXTURES, "rust", "use_after_move.rs")
      rejected = ML50IR.run(["rustc", "--edition", "2021", bad, "-o", File.join(dir, "bad.exe")],
                            timeout: 120, chdir: dir)
      refute rejected.success?, "use-after-move must not compile"
      assert_match(/error\[E0382\]/, rejected.stderr)
    end
  end

  def test_uninitialized_native_detection_is_not_claimed
    status = ML50IR::Memory.native_uninit_status(ML50IR.toolchain)
    assert_includes %w[blocked available_but_not_integrated], status.fetch("status")
    refute_equal "verified", status.fetch("status")

    observed = ML50IR::Memory.run_case(
      "steps" => [{ "op" => "alloc", "size" => 1 }, { "op" => "read", "id" => 0, "off" => 0 }]
    )
    assert_equal "ub", observed.fetch("status")
    assert_equal "uninitialized_read", observed.fetch("ub")
  end

  private

  def rustc_available?
    ML50IR.run(["rustc", "--version"], timeout: 20).success?
  end

  def wsl_asan_available?
    return false unless ML50IR.wsl_available?

    @wsl_asan_available ||= ML50IR.wsl_bash(
      "printf 'int main(void){return 0;}' > /tmp/ml50ir_asan.c && " \
      "gcc -fsanitize=address /tmp/ml50ir_asan.c -o /tmp/ml50ir_asan && /tmp/ml50ir_asan",
      timeout: 60
    ).success?
  end

  def run_c_fixture(name)
    dir = File.join(ROOT, "tmp", "ml50ir-c-test-#{Process.pid}-#{rand(1_000_000)}")
    FileUtils.mkdir_p(dir)
    source = File.join(FIXTURES, "c", name)
    compile = ML50IR.wsl_bash(
      "cd #{ML50IR.wsl_path(dir)} && gcc -fsanitize=address,undefined -fno-omit-frame-pointer -g -O0 " \
      "#{ML50IR.wsl_path(source)} -o probe",
      timeout: 120
    )
    return [compile, compile] unless compile.success?

    run = ML50IR.wsl_bash(
      "cd #{ML50IR.wsl_path(dir)} && ASAN_OPTIONS=detect_leaks=0:abort_on_error=1 ./probe",
      timeout: 30
    )
    [compile, run]
  ensure
    FileUtils.rm_rf(dir) if dir
  end
end
