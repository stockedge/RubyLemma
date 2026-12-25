#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "fileutils"
require "tmpdir"
require_relative "../lib/rails_formal/gap_45_diff_perf"

# Issue #45 CLI: GAP.45.1 PR diff verification benchmark and GAP.45.2
# interruption/corruption/stale-cache recovery against neutral fixtures.
module Gap45DiffPerfCLI
  V = RailsFormal::Gap45DiffPerf
  ROOT = File.expand_path("..", __dir__)

  module_function

  def usage
    <<~USAGE
      Usage:
        gap_45_diff_perf.rb --help
        gap_45_diff_perf.rb benchmark [options]
          --iterations N                 Repetitions per fixture/change/mode (default: 20, goal requires >=20)
          --sizes LIST                   Comma-separated: small,large (default: small,large)
          --changes LIST                 Comma-separated: local,shared_dependency,schema_change,toolchain_change
          --cache-modes LIST             Comma-separated: cold,warm (default: cold,warm)
          --parallelism N                Worker threads (default: 2)
          --max-memory-mb N              Recorded/checked peak RSS budget in MiB (default: 512)
          --timeout SECONDS              Per-check timeout seconds, included in metrics (default: 300)
          --goal-p95-seconds SECONDS     #50 warm p95 threshold (default: 300 = 5 minutes)
          --seed N                       Recorded benchmark seed (default: 45)
          --workspace DIR                Work directory (default: temporary directory cleaned up)
          --output PATH                  Write JSON report to PATH
        gap_45_diff_perf.rb recovery [options]
          --parallelism N                Worker threads (default: 3)
          --max-memory-mb N              Recorded peak RSS budget in MiB (default: 512)
          --timeout SECONDS              Per-check timeout seconds (default: 30)
          --workspace DIR                Work directory (default: temporary directory cleaned up)
          --output PATH                  Write JSON report to PATH
      Exit codes: 0 passed, 1 report produced but checks failed, 2 invalid input.
    USAGE
  end

  def split_list(value)
    value.to_s.split(",").map(&:strip).reject(&:empty?).uniq
  end

  def build_parser(mode, options)
    OptionParser.new do |opts|
      opts.banner = usage
      if mode == "benchmark"
        opts.on("--iterations N", Integer, "Repetitions per scenario (default 20)") { |v| options[:iterations] = v }
        opts.on("--sizes LIST", "Fixture sizes comma-separated") { |v| options[:sizes] = split_list(v) }
        opts.on("--changes LIST", "Change types comma-separated") { |v| options[:changes] = split_list(v) }
        opts.on("--cache-modes LIST", "Cache modes comma-separated") { |v| options[:cache_modes] = split_list(v) }
        opts.on("--goal-p95-seconds SECONDS", Float, "Warm p95 goal threshold in seconds") { |v| options[:goal_p95_seconds] = v }
        opts.on("--seed N", Integer, "Recorded seed") { |v| options[:seed] = v }
      end
      opts.on("--parallelism N", Integer, "Worker threads") { |v| options[:parallelism] = v }
      opts.on("--max-memory-mb N", Integer, "Peak RSS budget MiB") { |v| options[:max_memory_mb] = v }
      opts.on("--timeout SECONDS", Float, "Per-check timeout seconds") { |v| options[:timeout_seconds] = v }
      opts.on("--workspace DIR", "Work directory") { |v| options[:workspace] = v }
      opts.on("--output PATH", "JSON output path") { |v| options[:output] = v }
      opts.on("-h", "--help", "Show this help") { options[:help] = true }
    end
  end

  def validate_benchmark!(options)
    raise V::InvalidInput, "iterations must be positive" unless options[:iterations].is_a?(Integer) && options[:iterations].positive?
    raise V::InvalidInput, "sizes must be within #{V::SIZES.join(', ')}" unless
      !options[:sizes].empty? && (options[:sizes] - V::SIZES).empty?
    raise V::InvalidInput, "changes must be within #{V::CHANGE_TYPES.join(', ')}" unless
      !options[:changes].empty? && (options[:changes] - V::CHANGE_TYPES).empty?
    raise V::InvalidInput, "cache-modes must be within #{V::CACHE_MODES.join(', ')}" unless
      !options[:cache_modes].empty? && (options[:cache_modes] - V::CACHE_MODES).empty?
    raise V::InvalidInput, "parallelism must be positive" unless options[:parallelism].is_a?(Integer) && options[:parallelism].positive?
    raise V::InvalidInput, "max-memory-mb must be positive" unless options[:max_memory_mb].is_a?(Integer) && options[:max_memory_mb].positive?
    raise V::InvalidInput, "timeout must be positive" unless options[:timeout_seconds].is_a?(Numeric) && options[:timeout_seconds].positive?
    raise V::InvalidInput, "goal-p95-seconds must be positive" unless options[:goal_p95_seconds].is_a?(Numeric) && options[:goal_p95_seconds].positive?
  end

  def validate_recovery!(options)
    raise V::InvalidInput, "parallelism must be positive" unless options[:parallelism].is_a?(Integer) && options[:parallelism].positive?
    raise V::InvalidInput, "max-memory-mb must be positive" unless options[:max_memory_mb].is_a?(Integer) && options[:max_memory_mb].positive?
    raise V::InvalidInput, "timeout must be positive" unless options[:timeout_seconds].is_a?(Numeric) && options[:timeout_seconds].positive?
  end

  def run(argv)
    argv = argv.dup
    if argv.empty?
      warn usage
      return 2
    end
    if %w[-h --help help].include?(argv.first)
      puts usage
      return 0
    end

    mode = argv.shift
    unless %w[benchmark recovery].include?(mode)
      warn "gap_45_diff_perf: unknown mode #{mode.inspect}"
      warn usage
      return 2
    end

    options = {
      iterations: V::DEFAULT_ITERATIONS,
      sizes: V::SIZES.dup,
      changes: V::CHANGE_TYPES.dup,
      cache_modes: V::CACHE_MODES.dup,
      parallelism: mode == "benchmark" ? V::DEFAULT_PARALLELISM : 3,
      max_memory_mb: V::DEFAULT_MAX_MEMORY_MB,
      timeout_seconds: mode == "benchmark" ? V::DEFAULT_TIMEOUT_SECONDS : 30.0,
      goal_p95_seconds: V::PR_GOAL_P95_SECONDS,
      seed: 45
    }
    parser = build_parser(mode, options)
    begin
      parser.parse!(argv)
    rescue OptionParser::ParseError => error
      warn "gap_45_diff_perf: #{error.message}"
      return 2
    end
    if options[:help]
      puts parser
      return 0
    end
    unless argv.empty?
      warn "gap_45_diff_perf: unexpected arguments: #{argv.join(' ')}"
      return 2
    end

    temporary_workspace = options[:workspace].nil? || options[:workspace].to_s.strip.empty?
    workspace = temporary_workspace ? Dir.mktmpdir("gap45-diff-perf-") : File.expand_path(options[:workspace].to_s)
    begin
      result = if mode == "benchmark"
        validate_benchmark!(options)
        V::BenchmarkEngine.new(
          workspace: workspace,
          iterations: options.fetch(:iterations),
          sizes: options.fetch(:sizes),
          changes: options.fetch(:changes),
          cache_modes: options.fetch(:cache_modes),
          parallelism: options.fetch(:parallelism),
          max_memory_mb: options.fetch(:max_memory_mb),
          timeout_seconds: options.fetch(:timeout_seconds),
          goal_p95_seconds: options.fetch(:goal_p95_seconds),
          seed: options.fetch(:seed)
        ).run
      else
        validate_recovery!(options)
        V.run_recovery(
          workspace: workspace,
          parallelism: options.fetch(:parallelism),
          timeout_seconds: options.fetch(:timeout_seconds),
          max_memory_mb: options.fetch(:max_memory_mb)
        )
      end
      text = "#{JSON.pretty_generate(result)}\n"
      if options[:output]
        output_path = File.expand_path(options[:output].to_s)
        FileUtils.mkdir_p(File.dirname(output_path))
        File.write(output_path, text, encoding: "utf-8")
      else
        puts text
      end
      result["status"] == "passed" ? 0 : 1
    ensure
      FileUtils.rm_rf(workspace) if temporary_workspace
    end
  rescue V::InvalidInput => error
    warn "gap_45_diff_perf: #{error.message}"
    2
  rescue SystemCallError, IOError => error
    warn "gap_45_diff_perf: #{error.class}: #{error.message}"
    2
  end
end

exit Gap45DiffPerfCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
