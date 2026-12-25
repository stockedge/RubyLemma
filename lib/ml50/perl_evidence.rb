# frozen_string_literal: true

require_relative "native_json"

module ML50
  module PerlEvidence
    module_function

    CONTRACT = {
      "inputs" => "c9b22856ecd8f2855328510bad4b9d0f0b68a28996b3e7eb62542d2377acf233",
      "invalid" => "467cbdb026cf7f61178dd208f2a47d5b6b98c19f50209d381c703f82329c4db3",
      "ir" => "3b8f0e55381bdc931ed3355abfb123e1d85a9fe91c8aeb52273e30f5ce6ddfa6"
    }.freeze
    CHANGES = [
      ["() : undef", "() : 0"], ["() : undef", "(0) : undef"], ['eq "$target"', '== "$target"'],
      ["== $target", "eq $target"], ["$truth = $raw ?", "$truth = defined($raw) ?"],
      ["$target >= 0", "$target > 0"], ["$valid, $text, $number", "$valid, $number, $text"],
      ["$truth) : $valid", "$truth) : $number"]
    ].freeze

    def result(raw, target, mutation)
      if raw.nil?
        return "0|0||0|0|void" if mutation == 0
        return "_|1|0|0|0|void" if mutation == 1
        return "_|0||0|0|void"
      end
      # The closed domain includes only integral numeric prefixes, even for 1.0 and 1e0.
      string_eq = raw == target.to_s ? 1 : 0
      numeric_eq = raw.to_i == target ? 1 : 0
      text = mutation == 2 ? numeric_eq : string_eq
      number = mutation == 3 ? string_eq : numeric_eq
      truth = mutation != 4 && ["", "0"].include?(raw) ? 0 : 1
      valid = text == 1 && number == 1 && target >= (mutation == 5 ? 1 : 0) ? 1 : 0
      fields = mutation == 6 ? [valid, number, text, truth] : [valid, text, number, truth]
      scalar = mutation == 7 ? number : valid
      warnings = mutation != 3 && ["", "abc", "1x"].include?(raw) ? 1 : 0
      "#{scalar}|4|#{fields.join(',')}|#{warnings}|#{warnings}|void"
    end

    def validate!(report)
      CONTRACT.each do |key, digest|
        actual = RailsFormal::ML50Evidence.canonical_contract_sha256("value" => report.fetch(key))
        raise "changed Perl #{key}" unless actual == digest
      end
      logs = report.fetch("log").select { |l| l["argv"].last == "tools/ml50_perl_native.py" }
      # JSON::PP formerly emitted PPI token fields in randomized hash order.
      legacy = report.dig("files", "tools/ml50_perl_driver.pl") == "b4a4da4507cd08dfef23466b5f25d54269df81c16b6d61d1474687fd0391c228"
      tree = legacy ? "e0ccba4c28082068e28246349bf19530f675353c982b327a1fab4df97f754a0d" :
                      "654c98cd8a80b7245f6b1d0f8616f7e296191c86b5461c9f03259e95cd0b5f97"
      unless report["seed"] == 127 && logs.size == 3 && logs.first["stdout"] == tree &&
             Digest::SHA256.hexdigest(report.fetch("reverse")) == "e641f10148c7f0f15d36d3ef267d61e3dec6845995cc5262ebbf583afbee7fc0" &&
             report["generated_sha256"] == "de150e921c76da612e5a4cb27257c60bb013674d1257ff2ebe4470472822018e"
        raise "changed Perl frontend or translation"
      end
      source = File.read(File.expand_path("../../test/fixtures/ml50/perl127/validate.pl", __dir__)).gsub("\r\n", "\n")
      rows = report.fetch("inputs")
      expected = report.fetch("expected")
      batches = [expected, expected, ["guard"] * report.fetch("invalid").size]
      replay = CHANGES.map.with_index do |change, index|
        values = rows.map { |s, n| result(s, n, index) }
        i = values.each_index.find { |j| values[j] != expected[j] }
        witness = { "change" => change, "sha256" => Digest::SHA256.hexdigest(source.sub(*change)),
                    "input" => rows.fetch(i), "expected" => expected[i], "actual" => values[i] }
        raise "wrong Perl witness #{index}" unless report["mutants"][index].eql?(witness)
        batches << values
        [values[i]]
      end
      [batches, replay].each_with_index do |batch, index|
        digest = Digest::SHA256.hexdigest(NativeJSON.encoded(batch) + "\n")
        raise "wrong Perl batch #{index}" unless logs[index + 1]["stdout"] == digest
      end
    end
  end
end
