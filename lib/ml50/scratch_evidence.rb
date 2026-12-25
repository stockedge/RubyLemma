# frozen_string_literal: true

require_relative "../rails_formal/ml50_evidence"

module ML50
  module ScratchEvidence
    module_function

    CHANGES = [
      ["operator_add", "operator_subtract"], ["operator_gt", "operator_lt"],
      ["event_broadcastandwait", "event_broadcast"], [%("10"\n), %("11"\n)],
      [%("4",\n            "-2"), %("5",\n            "-2")],
      ['"-2"', '"2"'], ['"8"', '"0"'], ['"-1"', '"1"']
    ].map(&:freeze).freeze
    INVALID = [[1.5, "1"], [nil, "1"], ["21", "1"], ["-21", "2"], ["1", "random"], ["1", 1], ["1", "any"]].freeze

    def trace(row, edit = nil)
      x, i = row
      base = { true => 1, false => 0, "0x10" => 16 }.fetch(x) { x.to_i }
      pos = i == "last" ? 3 : i.to_i
      points = [edit == 4 ? 5 : 4, edit == 5 ? 2 : -2, edit == 6 ? 0 : 8]
      delta = pos.between?(1, 3) ? points[pos - 1] : 0
      score = edit == 0 ? base - delta : base + delta
      high = edit == 1 ? score < 10 : score > (edit == 3 ? 11 : 10)
      first = edit == 2 ? "#{score},0,1,1" : "#{score},0,0,2"
      idle = "#{score},#{high || edit == 7 ? 1 : -1},1,0"
      [first, idle, idle, idle].join("|")
    end

    def verify_browser!(entry, input, lanes)
      browser = entry.fetch("browser")
      argv = entry.fetch("argv")
      unless %w[chrome.exe google-chrome chrome google-chrome-stable chromium].include?(argv.first) &&
             argv.drop(1) == %w[--headless --disable-background-networking --disable-gpu --no-first-run --user-data-dir={private} --dump-dom {page}] &&
             browser.match?(%r{HeadlessChrome/\d+\.}) && entry["exit"] == 0 && entry["input"] == input &&
             entry["stdout"] == Digest::SHA256.hexdigest(JSON.generate([browser, lanes]))
        raise "wrong Scratch VM execution"
      end
    end

    def validate!(report)
      inputs = report.fetch("inputs")
      digest = ->(value) { RailsFormal::ML50Evidence.canonical_contract_sha256({ "value" => value }) }
      unless report["seed"] == 121 && report["invalid"] == INVALID &&
             digest.call(inputs) == "4df9990cd929953a16dafb773a437743e454a00efaa8dc5a5c3048e643144c40" &&
             digest.call(report["ir"]) == "18df5c9c3f0e829293241298e19d34717fe4ffd115129de2ecbae6f98ffe0aca" &&
             report["generated_sha256"] == "5af449c0c868a392217f858cd281291113e3f6c2fcb26b1f60aae1a91d44cf85" &&
             report["reverse_sha256"] == "0e5325ce03b9a8832b853174613f4a8e52274a1c6c4b76cc3c945277d68cf989" &&
             Digest::SHA256.hexdigest(report.fetch("reverse")) == report["reverse_sha256"]
        raise "changed Scratch corpus or generated program"
      end
      expected = inputs.map { |row| trace(row) }
      raise "wrong Scratch tick" unless expected == report["expected"]

      mutants = report.fetch("mutants")
      raise "wrong Scratch mutations" unless mutants.map { |m| m["change"] } == CHANGES

      batch = [expected + ["guard"] * INVALID.size] * 2
      replay = mutants.each_with_index.map do |m, j|
        values = inputs.map { |row| trace(row, j) }
        batch << values
        i = inputs.each_index.find { |k| values[k] != expected[k] }
        unless i && inputs[i] == m["input"] && m["actual"] == values[i] && m["expected"] == expected[i]
          raise "wrong Scratch witness #{j}"
        end
        [values[i]]
      end
      log = report.fetch("log")
      raise "incomplete Scratch logs" unless log.size == 5 && log.all? { |l| l["exit"] == 0 }

      verify_browser!(log[1], "934c8d96c278c0a9195a4259f007b76ae062eb109a7d385ffb5ac601dd7ae74d", batch)
      verify_browser!(log[2], "f8d9ed812182c8632f995a8c2266bea65716e370c0df87a082a2771ee9765994", replay)
    end
  end
end
