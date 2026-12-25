# frozen_string_literal: true

require "digest"
require "open3"

module GML144
  module_function

  ROOT = File.expand_path("..", __dir__)
  HASHES = {
    "create" => "774360b8d0a5a5f820a22a6b3d8a0e6cbc67d506749403c99835a9328d2218b5",
    "begin" => "c0c3d9b2ae8a252ec7699615ee07d6ffb442855956abba3bde00bd4a7f5a77e6",
    "step" => "0c7e14a1f3b66bc5ec66e2c8def0ffa82fd8853fee4bfb04ffdd58f2ddb28b02",
    "end" => "e0332c050ccc92950fc4f19858cf5df9396e43233b154560ab28a77d28bb2c4d"
  }.freeze
  IR = Data.define(:goal_twice, :start_byte, :end_byte)

  def sources
    HASHES.keys.to_h do |key|
      [key, File.read(File.join(ROOT, "test/fixtures/ml50/gml144/#{key}.gml")).gsub("\r\n", "\n")]
    end
  end

  def parse(files)
    raise "event set" unless files.keys.sort == HASHES.keys.sort
    text = files.fetch("end").b
    m = /self\.points >= ((?:0|[1-9][0-9]?)\.[05])\)/.match(text)
    raise "unsupported real" unless m
    start, stop = m.offset(1)
    normalized = text.dup
    normalized[start...stop] = "10.0"
    files.merge("end" => normalized).each do |name, source|
      raise "unsupported #{name}" unless Digest::SHA256.hexdigest(source) == HASHES.fetch(name)
    end
    IR.new((Rational(m[1]) * 2).to_i, start, stop)
  end

  def expected(ir)
    vals = [-21,-2,-1,0,1,2,19,20,21]
    domain = %w[waiting absent live].product(vals, vals)
    domain.each_index.flat_map do |i|
      [0,1].map do |j|
        state, value, delta = domain[(i + j*17) % domain.length]
        if state == "live"
          value += delta
          state = value < ir.goal_twice ? "playing" : "won"
        end
        "ML144 #{i} #{j} #{value} #{state}"
      end
    end
  end

  def model(ir)
    raise "invalid goal" unless (0..199).cover?(ir.goal_twice) && ir.goal_twice.is_a?(Integer)
    driver = File.read(File.join(ROOT, "tools/ml50_gml.lean.in"))
    out, err, status = Open3.capture3("lake", "env", "lean", "--stdin",
      stdin_data: driver + "\n#eval play144 #{ir.goal_twice}\n", chdir: ROOT)
    raise err + out[0,300] unless status.success?
    rows = out.lines.map(&:chomp)
    raise "Lean mismatch" unless rows.length == 486 && rows == expected(ir)
    rows
  end

  def check_log(lines, rows)
    raise "incomplete log" unless lines.size == 486 && rows.size == 486
    lines.each_slice(2).with_index do |pair, i|
      want = rows.slice(i*2,2)
      raise "frame #{i} expected #{want} got #{pair}" unless pair.sort == want
    end
    true
  end
end

if $PROGRAM_NAME == __FILE__
  abort "supply a GameMaker trace" unless ARGV.length == 1
  rows = GML144.model(GML144.parse(GML144.sources))
  GML144.check_log(File.readlines(ARGV.first, chomp: true), rows)
  puts "Trace matches. Runner provenance requires separate verification."
end
