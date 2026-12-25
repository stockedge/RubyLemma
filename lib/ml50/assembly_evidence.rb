# frozen_string_literal: true

require_relative "native_json"

module ML50
  module AssemblyEvidence
    module_function

    CHANGES = [
      ["add al,", "sub al,"], ["setc ", "setnc "], ["seto ", "setno "],
      ["setz ", "setnz "], ["sets ", "setns "], ["jl ", "jle "],
      ["ja ", "jae "], ["mov BYTE PTR [rdi], al", "mov BYTE PTR [rdi], 0"]
    ].map(&:freeze).freeze

    def result(a, b, mutation)
      sub = mutation.zero?
      wide = sub ? a - b : a + b
      r = wide & 255
      carry = wide.between?(0, 255) ? 0 : 1
      overflow = ((a ^ r) & (sub ? a ^ b : b ^ r)) >> 7
      flags = [carry, overflow, r.zero? ? 1 : 0, r >> 7]
      flags[mutation - 1] ^= 1 if mutation.between?(1, 4)
      signed = r >= 128 ? r - 256 : r
      status = if signed < (mutation == 5 ? -31 : -32)
                 1
               elsif r > (mutation == 6 ? 99 : 100)
                 2
               else
                 0
               end
      stored = status.zero? ? (mutation == 7 ? 0 : r) : a
      [status, stored, b, *flags].join(" ")
    end

    def add_flags(a, b)
      r = (a + b) & 255
      parity = r.to_s(2).count("1").even? ? 1 : 0
      aux = ((a ^ b ^ r) >> 4) & 1
      overflow = ((a ^ r) & (b ^ r)) >> 7
      [r, (a + b) >> 8, parity, aux, r.zero? ? 1 : 0, r >> 7, overflow].join(" ")
    end

    # Only the finite byte domain is cached. Source and report are checked on every call.
    def enumeration
      @enumeration ||= begin
        original = Digest::SHA256.new
        flags = Digest::SHA256.new
        digests = CHANGES.map { Digest::SHA256.new }
        first = []
        256.times do |a|
          256.times do |b|
            expected = ProfileEvidence.assembly_result(a, b)
            original.update(expected).update("\n")
            flags.update(add_flags(a, b)).update("\n")
            digests.each_with_index do |digest, i|
              actual = result(a, b, i)
              digest.update(actual).update("\n")
              first[i] ||= [[a, b].freeze, expected.freeze, actual.freeze].freeze if actual != expected
            end
          end
        end
        [original.hexdigest.freeze, flags.hexdigest.freeze, first.freeze,
         digests.map { |digest| digest.hexdigest.freeze }.freeze].freeze
      end
    end

    def validate!(report)
      ir = report.fetch("ir")
      unless RailsFormal::ML50Evidence.canonical_contract_sha256("value" => ir) ==
             "d46ace1a0bf41b1c79e6e15084f49f66bf813028070cce05a8c3ac86dc9661f7" &&
             report["generated_sha256"] == "108754cde0ed8dff33c206d37314f448c5794eb2691cb3d59fd4414654107463"
        raise "changed assembly decode or translation"
      end
      source = File.read(File.expand_path("../../test/fixtures/ml50/assembly129/range.s", __dir__)).gsub("\r\n", "\n")
      digest, flag_digest, first, outputs = enumeration
      flags = { "count" => 65_536, "sha256" => flag_digest }
      raise "missing ADD probe" unless report["add_flags"] == { "lean" => flags, "native" => flags }
      mutants = CHANGES.map.with_index do |change, i|
        input, expected, actual = first.fetch(i)
        { "change" => change, "input" => input, "expected" => expected, "actual" => actual,
          "sha256" => Digest::SHA256.hexdigest(source.gsub(*change)), "output_sha256" => outputs[i] }
      end
      raise "incorrect assembly mutation" unless report.fetch("mutants").eql?(mutants)
      nodes = ir.fetch("ops").map { |op| op.values_at("address", "encoding", "operation", "operands") }
      original = { "nodes" => nodes, "count" => 65_536, "sha256" => digest }
      campaign = original.merge("add_flags" => flags, "reverse" => digest, "mutants" => mutants)
      log = report.fetch("log")
      args = %w[python3 -I -B tools/ml50_assembly_native.py]
      unless log[0]["argv"].last(4) == args && log[2]["argv"].last(5) == args + ["--campaign"] &&
             log[1]["argv"].first(4) == %w[lake env lean --run] &&
             log[1]["stdout"] == "ce6553aa3b93a1506c7d18ef19765f18b4c26cbd49b1d12b3f9aa64f7af8bb9a" &&
             log[0]["stdout"] == Digest::SHA256.hexdigest(NativeJSON.encoded(original) + "\n") &&
             log[2]["stdout"] == Digest::SHA256.hexdigest(NativeJSON.encoded(campaign) + "\n")
        raise "inconsistent assembly execution log"
      end
      original.except("nodes")
    end
  end
end
