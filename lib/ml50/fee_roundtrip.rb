# frozen_string_literal: true

require_relative "sdk"
require "digest"
require "tmpdir"

module ML50
  # The 1.x SDK admits straight-line integer arithmetic. Supply the two
  # precomputed inputs explicitly rather than silently lowering unsupported
  # branch or division semantics through a different adapter.
  class FeeRoundtrip
    PROFILES = { "ruby" => "ruby-subset/1", "python" => "python-subset/1",
                 "typescript" => "typescript-subset/1", "go" => "go-int64/1" }.freeze
    CONTRACT = {
      sdk: "1.0.0", protocol: 1, result: "ml50.sdk-result/1",
      ir: "ml50.ir/1", lir: "ml50.lir/1", adapter: "1.0.0"
    }.freeze

    def initialize(root)
      @root = root
      @host = SDK::Host.new(root: root)
    end

    def self.verify_versions!(result, lang)
      response = result.fetch("response")
      actual = { sdk: result["sdk_version"], protocol: response["protocol_version"],
                 result: result["schema_version"], ir: response["schema_version"],
                 lir: response.dig("program", "lowered", "schema_version"),
                 adapter: response.dig("adapter", "version") }
      unless CONTRACT.eql?(actual) && result.dig("adapter", "profile") == PROFILES.fetch(lang) &&
             result.dig("adapter", "origin") == "detection" && response["language"] == lang &&
             response.dig("adapter", "id") == "ml50-#{lang}"
        raise "incompatible #{lang} SDK or adapter: #{actual}"
      end
    end

    def lower(lang, path, value)
      result = @host.run(language: lang, source_path: path, stage: "all", timeout_ms: 90_000)
      unless result["success"] && result["outcome"] == "ok" && result["exit_code"] == 0
        raise "#{lang} SDK #{result['outcome']}: #{result['diagnostics'].first}"
      end
      self.class.verify_versions!(result, lang)
      response = result.fetch("response")
      execution = response.fetch("execution")
      unless execution["status"] == "ok" && execution["value_kind"] == "integer" && execution["value"].eql?(value)
        raise "#{lang} SDK integer execution mismatch"
      end
      lir = response.fetch("program").fetch("lowered")
      emitted = response.fetch("artifacts").fetch("emitted")
      text = emitted.fetch("text")
      raise "emitted digest mismatch" unless Digest::SHA256.hexdigest(text) == emitted.fetch("sha256")
      [text, { source_sha256: Digest::SHA256.file(path).hexdigest,
               emitted_sha256: emitted["sha256"], execution: execution, runtime: response.dig("adapter", "runtime"),
               lir_sha256: Digest::SHA256.hexdigest(SDK::CanonicalJSON.dump(lir)) }]
    end

    def run(lang, ext, tmp, oracle)
      selected = oracle.select { |row| row[2] == 1 }
      raise "missing authorized requests" unless selected.size == 2000
      sample = selected.find { |row| row.first(2) == [1, 500] }.fetch(3)
      path = File.join(@root, "test/fixtures/ml50/fee/fee.#{ext}")
      emitted, first = lower(lang, path, sample)
      dir = Dir.mktmpdir("roundtrip", tmp)
      generated = File.join(dir, "fee.#{ext}")
      File.binwrite(generated, emitted)
      again, second = lower(lang, generated, sample)
      raise "unstable #{lang} round trip" unless again == emitted && first[:lir_sha256] == second[:lir_sha256]

      # Preserve the emitted calculation and vary only its two input declarations.
      source = harness(lang, emitted)
      file = "policy.#{ext}"
      File.binwrite(File.join(dir, file), source)
      lines = yield(file, dir).lines
      raise "#{lang} incomplete native fee trace" unless lines.size == selected.size
      lines.zip(selected).each do |line, (role, amount, _, fee, *)|
        expected = [role, amount, amount / 10, amount >= 500 ? 2 : 0, fee]
        raise "#{lang} fee mismatch at #{role},#{amount}" unless JSON.parse(line).eql?(expected)
      end
      { language: lang, profile: PROFILES.fetch(lang), original: first, roundtrip: second,
        harness_sha256: Digest::SHA256.hexdigest(source), comparisons: lines.size }
    end

    def harness(lang, text)
      body = text.dup
      { "bucket" => ["50", "band"], "discount" => ["2", "rebate"] }.each do |name, (value, parameter)|
        binding = /^(\s*(?:var |let )?#{name}(?:: int|: number| int64)? = )#{value}(?=;?$)/
        raise "missing or ambiguous fee parameters" unless body.scan(binding).size == 1
        body.sub!(binding) { Regexp.last_match(1) + parameter }
      end
      case lang
      when "ruby", "python"
        inner = body.lines.map { |line| "    #{line}" }.join
        if lang == "ruby"
          "require 'json'\n[1,2].product((1..1000).to_a).each do |role,a|\n" \
            "    band, rebate = a.div(10), (a >= 500 ? 2 : 0)\n#{inner}" \
            "    puts JSON.generate([role,a,bucket,discount,fee])\nend\n"
        else
          "import json, itertools\nfor role,a in itertools.product((1,2),range(1,1001)):\n" \
            "    band, rebate = a // 10, 2 if a >= 500 else 0\n#{inner}" \
            "    print(json.dumps([role,a,bucket,discount,fee]))\n"
        end
      when "typescript"
        "for (const role of [1,2]) for (let a=1;a<=1000;a++) {\n" \
          "const band=Math.floor(a/10), rebate=a>=500?2:0;\n#{body}\n" \
          "console.log(JSON.stringify([role,a,bucket,discount,fee]));\n}\n"
      when "go"
        body = body.sub("package fixture", "package main\nimport (\"encoding/json\"; \"os\")")
                   .sub("func Eval()", "func Eval(band, rebate int64)")
        body + <<~GO

          func main() {
            enc := json.NewEncoder(os.Stdout)
            for role := int64(1); role <= 2; role++ {
              for a := int64(1); a <= 1000; a++ {
                var rebate int64
                if a >= 500 { rebate = 2 }
                if err := enc.Encode([]int64{role,a,a/10,rebate,Eval(a/10,rebate)}); err != nil { panic(err) }
              }
            }
          }
        GO
      end
    end
  end
end
