# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require_relative "../lib/ml50/lean_audit"

module LanguageReplay
  module_function

  ROOT = File.expand_path("..", __dir__)
  CASES = {
    143 => ["Lua", "lua", 488, 6, %w[ruby tools/ml50_lua.rb]],
    148 => ["PowerShell", "powershell", 1331, 6, %w[ruby tools/ml50_powershell.rb]],
    151 => ["VBScript", "vbscript", 176, 6, %w[ruby tools/ml50_vbscript.rb wsh]],
    153 => ["TypeScript", "typescript", 612, 7, %w[node tools/ml50_typescript.cjs]]
  }.freeze

  def capture(*args, input: "")
    out, err, status = Open3.capture3(*args, stdin_data: input, chdir: ROOT)
    raise "#{args.first} failed #{err[0,300]} #{out[0,200]}" unless status.success? && err.empty?
    out.gsub("\r\n","\n").force_encoding("UTF-8")
  end

  def validate(lines, issue)
    _, _, count, mutations, = CASES.fetch(issue)
    hash = /[0-9a-f]{64}/
    pattern = case issue
              when 143 then /\A#{count} (#{hash}) (#{hash})\z/
              when 153 then /\A(#{hash}) (#{hash})\z/
              else /\A(#{hash}) #{count} (#{hash})\z/
              end
    offset = [143,153].include?(issue) ? 2 : 1
    raise "unexpected log size" unless lines.size == offset + 2 + mutations
    if issue == 153
      meta = JSON.parse(lines.first)
      raise "wrong domain" unless meta["domain"] == count && meta["issue"] == issue
    end
    traces = lines.slice(offset,2).map { |s| pattern.match(s)&.captures }
    raise "missing or conflicting traces" unless traces.all? && traces.map(&:first).uniq.size == 2 &&
      traces.map(&:last).uniq.size == 1
    sites = lines.last(mutations).map do |line|
      m = if issue == 153
            /\A(.+) ([1-9]\d*) (\d+) (\w+) (\w+)\z/.match(line)
          else
            /\A(.+?) (?:(\d+) )?row (\d+) expected (.+) (?:observed|got) (.+)\z/.match(line)
          end
      raise "invalid counterexample" unless m && m[3].to_i < count && m[4] != m[5] &&
        (issue == 143 || (1..count).cover?(m[2].to_i))
      m[1]
    end
    raise "duplicate mutant" unless sites.uniq.size == mutations
    traces.first.last
  end

  def run(issue)
    mod, stem, count, _, command = CASES.fetch(issue)
    revision = capture("git","rev-parse","HEAD").strip
    raise "dirty tree" unless capture("git","status","--porcelain").empty?
    file = "formal/ML50/#{mod}.lean"
    namespace = "ML50.ExtendedIR.#{mod}"
    names = File.read(File.join(ROOT,file)).scan(/^theorem (\w+)/).flatten
    raise "empty audit" if names.empty?
    qualified = names.map { |s| "#{namespace}.#{s}" }
    query = ["import ML50.#{mod}"] + qualified.map { |n| "#print axioms #{n}" } +
            qualified.map { |n| "#check #{n}" }
    build = capture("lake","build","--wfail","ML50.#{mod}")
    output = capture("lake","env","lean","--stdin",input: query.join("\n")+"\n").lines.map(&:chomp)
    axioms, types = ML50::LeanAudit.consume(output,names,namespace: namespace)
    raise "unexpected audit output" unless output.empty?
    log = capture(*command).lines.map(&:chomp)
    digest = validate(log,issue)
    paths = [file,command[1],"tools/ml50_#{stem}.lean.in","tools/ml50_language_replay.rb",
             "lib/ml50/lean_audit.rb","lean-toolchain","lakefile.toml"]
    paths << "tools/ml50_powershell_ast.ps1" if issue == 148
    paths.concat(Dir.glob("test/fixtures/ml50/#{stem}#{issue}/*",base:ROOT))
    raise "missing fixtures" unless paths.any? { |p| p.start_with?("test/") }
    hashes = paths.to_h { |p| [p,Digest::SHA256.file(File.join(ROOT,p)).hexdigest] }
    raise "revision changed" unless revision == capture("git","rev-parse","HEAD").strip &&
      capture("git","status","--porcelain").empty?
    host = case issue
           when 151
             capture("pwsh","-NoProfile","-Command",
                     'Get-Item "$env:windir/System32/cscript.exe","$env:windir/System32/vbscript.dll" -ErrorAction Stop | ForEach-Object { "$($_.Name) $($_.VersionInfo.FileVersion)" }').strip
           when 148 then JSON.parse(log.first).fetch("version")
           when 153 then JSON.parse(log.first).slice("typescript","node")
           when 143 then log.first(2)
           end
    {issue: issue, commit: revision, profile: mod, command: command, ruby: RUBY_DESCRIPTION, host: host,
     lean: capture("lean","--version").strip, build: build, sha256: hashes,
     domain: count, sampling: "exhaustive fixture domain", seed: nil,
     output_sha256: digest, log: log, axioms: axioms, types: types,
     scope: "Unsigned local comparison. No clean checkout, CI or closure attestation.",
     tcb: ["Lean kernel", "host runtimes", "source gate", "fixture and differential driver"]}
  end
end

if $PROGRAM_NAME == __FILE__
  puts JSON.pretty_generate(LanguageReplay.run(Integer(ARGV.fetch(0))))
end
