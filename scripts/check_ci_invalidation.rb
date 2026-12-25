#!/usr/bin/env ruby
# frozen_string_literal: true

# CI gate for proof-carrying invalidation. It binds the checked-in
# proof-carrying specification to the current files, links changed paths to the
# properties they affect, and fails closed when evidence, a contract, an
# implementation file, a proof source/extraction, or a dependency contract
# changed without refreshing the property's binding to the head commit.
#
# The gate is intentionally separate from the expensive Lean/Quint suite: it
# runs on every pull request in the governance job, while the full verification
# matrix remains authoritative for proof/model execution.
require "json"
require "open3"
require "optparse"
require_relative "../lib/rails_formal/proof_carrying"

module CheckCiInvalidation
  ROOT = File.expand_path("..", __dir__)
  P = RailsFormal::ProofCarrying

  module_function

  def git(root, *args)
    stdout, stderr, status = Open3.capture3("git", "-C", root, *args)
    raise "git #{args.join(' ')} failed: #{stderr.strip}" unless status.success?

    stdout
  end

  def resolve_head(root, head)
    return head if head.to_s.match?(/\A[0-9a-f]{7,40}\z/i)

    git(root, "rev-parse", "HEAD").strip
  rescue StandardError
    head.to_s
  end

  # Prefer an explicit base. Otherwise use the previous commit when it exists
  # so a manual dispatch on a branch still records the changed inputs. If no
  # base can be resolved, the report says so and keeps the binding check.
  def resolve_base(root, base)
    return [base, nil] if base && !base.empty? && !base.match?(/\A0+\z/)

    %w[HEAD^].each do |candidate|
      _out, _err, status = Open3.capture3("git", "-C", root, "rev-parse", "--verify", "#{candidate}^{commit}")
      return [candidate, nil] if status.success?
    end
    [nil, "no base commit was supplied and HEAD^ is unavailable"]
  rescue StandardError => error
    [nil, "cannot resolve a base commit: #{error.message}"]
  end

  def changed_files(root, base, head)
    return [] unless base

    out = git(root, "diff", "--name-only", "--diff-filter=ACDMRTUXB", base, head)
    out.split(/\r?\n/).map(&:strip).reject(&:empty?).uniq.sort
  rescue StandardError => error
    raise OptionParser::ParseError, "cannot diff #{base}..#{head}: #{error.message}"
  end

  def render_markdown(report)
    invalidation = report.fetch("invalidation")
    lines = [
      "# CI invalidation gate",
      "",
      "- **Status**: `#{report.fetch('status')}`",
      "- **Head**: `#{report.fetch('head')}`",
      "- **Base**: `#{report['base'] || 'none'}`",
      "- **Changed paths**: #{invalidation.fetch('changed_paths').length}",
      "- **Re-verification required**: #{invalidation.fetch('properties').count { |row| row.fetch('reverification_required') }}",
      "- **Fallback full**: #{invalidation.fetch('fallback_full')}",
      "- **Binding check**: `#{report.dig('bindings', 'status')}`",
      "",
      "## Properties",
      "",
      "| Property | Re-verify | Binding commit | Re-verified at head |",
      "|---|---|---|---|"
    ]
    invalidation.fetch("properties").each do |row|
      lines << "| #{row.fetch('property')} | #{row.fetch('reverification_required')} | " \
               "`#{row.fetch('binding_commit')}` | #{row.fetch('reverified_at_head')} |"
    end
    lines.concat(["", "## Blockers", ""])
    blockers = report.fetch("blockers")
    lines.concat(blockers.empty? ? ["None recorded."] : blockers.map { |blocker| "- `#{blocker['kind']}`: #{blocker['reason']}" })
    lines << ""
    lines.join("\n")
  end

  def run(argv)
    options = {
      root: ROOT,
      input: File.join(ROOT, "rails_formal/assurance/proof_carrying.json"),
      changed_files: [],
      live: false
    }
    OptionParser.new do |parser|
      parser.banner = "Usage: scripts/check_ci_invalidation.rb [--base REF] [--head REF] " \
                      "[--changed-file PATH] [--input SPEC.json] [--output REPORT.json] [--markdown REPORT.md]"
      parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
      parser.on("--input PATH") { |value| options[:input] = File.expand_path(value) }
      parser.on("--base REF") { |value| options[:base] = value }
      parser.on("--head REF") { |value| options[:head] = value }
      parser.on("--changed-file PATH", "Repeatable; use instead of or in addition to a git diff") do |value|
        options[:changed_files] << value
      end
      parser.on("--live", "Re-run the Lean extraction as part of the binding check") { options[:live] = true }
      parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
      parser.on("--markdown PATH") { |value| options[:markdown] = File.expand_path(value) }
    end.parse!(argv)

    root = options.fetch(:root)
    document = JSON.parse(File.read(options.fetch(:input), encoding: "utf-8"))
    head = resolve_head(root, options[:head])
    base, base_note = resolve_base(root, options[:base])
    changed = options.fetch(:changed_files).map(&:to_s)
    changed.concat(changed_files(root, base, head)) if base
    changed = changed.uniq.sort

    gate = P::Invalidation.gate(
      document, changed_paths: changed, head: head, root: root, live: options[:live]
    )
    source = if options.fetch(:changed_files).empty?
      base ? "git-diff" : "no-diff"
    else
      base ? "explicit+git-diff" : "explicit"
    end
    report = gate.merge(
      "base" => base,
      "base_note" => base_note,
      "changed_files_source" => source,
      "generated_at" => Time.now.utc.iso8601
    )
    File.write(options[:output], JSON.pretty_generate(report) + "\n") if options[:output]
    File.write(options[:markdown], render_markdown(report) + "\n") if options[:markdown]
    puts JSON.pretty_generate(report) unless options[:output]
    warn "CI invalidation gate: #{report.fetch('status')} " \
         "(#{report.dig('invalidation', 'properties').count { |row| row.fetch('reverification_required') }} " \
         "propert#{report.dig('invalidation', 'properties').count { |row| row.fetch('reverification_required') } == 1 ? 'y' : 'ies'} " \
         "require re-verification; fallback_full=#{report.dig('invalidation', 'fallback_full')})"
    report.fetch("status") == "failed" ? 1 : 0
  rescue OptionParser::ParseError, JSON::ParserError, KeyError, ArgumentError => error
    warn "check_ci_invalidation: #{error.message}"
    2
  end
end

exit CheckCiInvalidation.run(ARGV) if $PROGRAM_NAME == __FILE__
