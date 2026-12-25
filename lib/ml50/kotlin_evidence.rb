# frozen_string_literal: true

module ML50
  module KotlinEvidence
    module_function

    CHANGES = [
      ["base + 1\n", "base - 1\n"], ["base + 10", "base - 10"], ["base - 1", "base + 1"],
      ["value >= 0", "value > 0"], ["role.enabled &&", "!role.enabled &&"],
      ["Admin -> true", "Admin -> false"], ["Guest -> false", "Guest -> true"],
      ['return "missing"', 'return "denied"']
    ].freeze
    INVALID = [["role.enabled", "role.unknown"], ["role: Role?, base: Int", "role: Role?, base: Long"]].freeze
    DIAGNOSTICS = (["[UNRESOLVED_REFERENCE]", "[ARGUMENT_TYPE_MISMATCH]", "IllegalStateException: unknown role"] +
                   ["NumberFormatException"] * 4 + ["IllegalArgumentException: Failed requirement"]).freeze

    def result(row, index)
      role, base = row
      return index == 7 ? "denied" : "missing" if role == "null"

      increment = case role
                  when "admin" then index == 1 ? -10 : 10
                  when "guest" then index == 2 ? 1 : -1
                  else index.zero? ? -1 : 1
                  end
      score = (base + increment + 2**31) % (2**32) - 2**31
      allowed = case role
                when "admin" then index != 5
                when "guest" then index == 6
                else (role == (index == 4 ? "off" : "on")) && score >= (index == 3 ? 1 : 0)
                end
      "#{score} #{allowed}"
    end

    def jvm!(entry, name, rows, values, legacy)
      path = name == "MainKt" ? "original" : "generated"
      cp = "{tmp}/#{path}/classes:{jars}/kotlin-stdlib-2.2.21.jar"
      input = rows.map { |row| row.join(" ") }.join("\n") + "\n"
      output = values.empty? ? "" : values.join("\n") + "\n"
      unless entry["argv"].map { |arg| arg.tr(";", ":") } == ["java", "-cp", cp, name] &&
             (legacy || entry["stdin"] == Digest::SHA256.hexdigest(input)) &&
             entry["stdout"] == Digest::SHA256.hexdigest(output)
        raise "inconsistent JVM execution for #{name}"
      end
    end

    def validate!(report)
      rows = report.fetch("inputs")
      expected = report.fetch("expected")
      log = report.fetch("log")
      legacy = report.dig("files", "tools/ml50_kotlin.py") == "1c65c8ffa8ab8653798f77fb6b217120872f9a79395dfc56d759d11610282c1d"
      ProfileEvidence.validate_native_log!(log, legacy ? 25 : 33, legacy ? [] : DIAGNOSTICS)
      gate = RailsFormal::ML50Evidence
      unless gate.canonical_contract_sha256("value" => rows) == "7797aaa47f84e9148d7a8755a7dcd8bc0735161859b2422f6b1a446a6b84ce13" &&
             gate.canonical_contract_sha256("value" => report.fetch("ir")) == "e8cf8af91322c29ececf733f722f0ef4da581ba94eb5fe08f14627cab9b5189d" &&
             report["generated_sha256"] == "7dcac4e87ae62d82e51d164c0d591dc3fa284826a83b36b412261d80ad16dde8" &&
             report["reverse_sha256"] == "459dbcea7fd6a06f7070ba30f1b95e32c3db9f17a6d92671800bbd5b280bce12" &&
             log[1]["stdout"] == Digest::SHA256.hexdigest(report.dig("ir", "bytecode")) &&
             log[2]["stdout"] == "0b3ee00e9dc17db43019507d213418b35fb28f14212b969e6ee17c3db52f1d48" &&
             log[-2]["stdout"] == Digest::SHA256.hexdigest(report.fetch("jvm") + "\n")
        raise "changed Kotlin translation or runtime"
      end
      [0, 3].each do |i|
        args = log[i]["argv"]
        flags = %w[org.jetbrains.kotlin.cli.jvm.K2JVMCompiler -no-stdlib -no-reflect -Werror -jvm-target 21]
        unless args.each_cons(flags.size).include?(flags) && args.include?("-Xphases-to-dump-before=JvmValidateIrBeforeLowering")
          raise "wrong Kotlin compilation"
        end
      end
      jvm!(log[4], "MainKt", rows, expected, legacy)
      jvm!(log[5], "regen.MainKt", rows, expected, legacy)
      source = File.read(File.expand_path("../../test/fixtures/ml50/kotlin137/Policy.kt", __dir__)).gsub("\r\n", "\n")
      CHANGES.each_with_index do |change, index|
        values = rows.map { |row| result(row, index) }
        i = values.each_index.find { |j| values[j] != expected[j] }
        witness = { "change" => change, "input" => rows.fetch(i), "actual" => values[i],
                    "expected" => expected[i], "sha256" => Digest::SHA256.hexdigest(source.gsub(*change)) }
        raise "wrong Kotlin witness" unless report["mutants"][index].eql?(witness)
        jvm!(log[6 + 2 * index], "m#{index}.MainKt", rows, values, legacy)
        jvm!(log[7 + 2 * index], "m#{index}.MainKt", [rows[i]], [values[i]], legacy)
      end
      return if legacy # New bindings require compiler and JVM rejection logs.

      INVALID.each_with_index do |change, i|
        entry = log[22 + i]
        unless entry["source"] == Digest::SHA256.hexdigest(source.sub(*change)) &&
               entry["argv"].last == "{tmp}/invalid#{i}.kt" && entry["diagnostic"] == DIAGNOSTICS[i] &&
               entry["stdout"] == Digest::SHA256.hexdigest("")
          raise "wrong Kotlin rejection"
        end
      end
      report.fetch("invalid").each_with_index do |line, i|
        entry = log[24 + i]
        raise "wrong JVM guard" unless entry["diagnostic"] == DIAGNOSTICS[i + 2]
        jvm!(entry, "regen.MainKt", [[line]], [], false)
      end
    end
  end
end
