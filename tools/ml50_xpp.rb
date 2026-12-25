# frozen_string_literal: true
require "open3"

module Xpp155
  module_function
  ROOT = File.expand_path("..",__dir__)
  AMOUNTS = [-10000,-125,-1,0,1,125,9999,10000].freeze

  def oracle
    [0,1,2].product(AMOUNTS,AMOUNTS,[false,true]).each_with_index.map do |(mode,base,fee,abort),i|
      original = mode.zero? ? "none" : "#{base}/#{mode-1}"
      action = case mode
               when 0 then "missing"
               when 2 then "already"
               else base < -fee ? "rejected" : abort ? "aborted" : "committed"
               end
      staged = %w[aborted committed].include?(action) ? "#{base+fee}/1" : original
      final = action == "committed" ? staged : original
      "ML155 #{i} #{action} #{staged} #{final}"
    end
  end

  def model
    driver = File.read(File.join(ROOT,"tools/ml50_xpp.lean.in"))
    out,err,status = Open3.capture3("lake","env","lean","--stdin",stdin_data:driver,chdir:ROOT)
    raise err + out[0,300] unless status.success? && err.empty?
    rows = out.lines.map(&:chomp)
    raise "model mismatch" unless rows.size == 384 && rows == oracle
    rows
  end

  def check(trace, expected)
    raise "invalid count" unless trace.size == 384 && expected.size == 384
    trace.each_with_index do |row,i|
      raise "case #{i} expected #{expected[i]} got #{row}" unless row == expected[i]
    end
    true
  end
end

if $PROGRAM_NAME == __FILE__
  abort "supply a Dynamics trace" unless ARGV.size == 1
  Xpp155.check(File.readlines(ARGV.first,chomp:true),Xpp155.model)
  puts "Trace matched. Verify target metadata and runner provenance separately."
end
