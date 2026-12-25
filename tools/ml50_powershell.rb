# frozen_string_literal: true
require "digest"
require "json"
require "open3"

module PowerShell148
  module_function

  ROOT = File.expand_path("..", __dir__)
  DOMAIN = [:null, nil, :stop, "-2", "010", false, true, 0, 9, 2**31-1, -2**31].freeze
  MUTANTS = [
    ["$sum -ge", "$sum -gt"], ["$missing += 1", "$missing += 2"],
    ["$used += 1", "$used += 0"], ["$sum +=", "$sum -="],
    ["throw 'halt'", "$missing += 1"], ["Write-Error -Message 'missing amount' -ErrorId MissingAmount -ErrorAction Continue", "$null = 0"]
  ].freeze

  def read(path)
    File.binread(File.join(ROOT,path)).gsub("\r\n","\n")
  end

  def command(*args, input: "")
    out, err, status = Open3.capture3(*args, stdin_data: input, chdir: ROOT)
    raise "#{args.first} #{err[0,500]} #{out[0,200]}" unless status.success? && err.empty?
    out.gsub("\r\n","\n")
  end

  def powershell(script, data = "")
    command("pwsh", "-NoLogo", "-NoProfile", "-NonInteractive", "-Command", script, input: data)
  end

  def lean(suffix)
    command("lake","env","lean","--stdin", input: read("tools/ml50_powershell.lean.in") + "\n" + suffix + "\n")
  end

  def lower(src)
    raise "non-ASCII source" unless src.ascii_only?
    ir = JSON.parse(powershell(read("tools/ml50_powershell_ast.ps1"), src))
    raise "wrong pwsh" unless ir["version"] == "7.6.9"
    n = ir.fetch("limit")
    raise "threshold" unless n.is_a?(Integer) && (0..9999).cover?(n)
    raise "span" unless src[ir.fetch("first")...ir.fetch("last")] == n.to_s
    generated = lean("#eval IO.println (ML50.ExtendedIR.PowerShell.emit #{n})")
    canonical = generated.sub("#{n}L -le $sum", "$sum -ge #{n}")
    raise "unsupported syntax" unless src == canonical && generated != src
    [ir, generated]
  end

  def reference(limit)
    DOMAIN.product(DOMAIN, DOMAIN).map do |batch|
      before = batch.take_while { |x| x != :stop }
      halted = before.size != batch.size
      amounts = before.reject { |x| x.nil? || x == :null }
      total = amounts.sum { |x| x == true ? 1 : x == false ? 0 : Integer(x.to_s,10) }
      [before.length + (halted ? 1 : 0),before.count(:null),amounts.length,total,before.count(nil),
       halted ? "halt" : "ok", !halted && total >= limit ? 1 : 0].join(" ")
    end
  end

  def run
    src = read("test/fixtures/ml50/powershell148/measure.ps1")
    ir, emitted = lower(src)
    puts JSON.generate(ir)
    limit = ir.fetch("limit")
    expected = reference(limit)
    model = lean("#eval replay148 #{limit}").lines.map(&:chomp)
    raise "model mismatch" unless model.length == 1331 && model == expected
    harness = read("test/fixtures/ml50/powershell148/driver.ps1")
    [src, emitted].each do |code|
      rows = powershell(code + "\n" + harness).lines.map(&:chomp)
      raise "native mismatch" unless rows == expected
      puts [Digest::SHA256.hexdigest(code), rows.length, Digest::SHA256.hexdigest(rows.join("\n"))].join(" ")
    end
    MUTANTS.each do |from,to|
      raise "mutation site" unless src.scan(from).size == 1
      rows = powershell(src.sub(from,to) + "\n" + harness).lines.map(&:chomp)
      raise "invalid execution" unless rows.size == expected.size
      bad = rows.each_index.select { |i| rows[i] != expected[i] }
      raise "undetected #{from}" if bad.empty?
      puts "#{from} #{bad.size} row #{bad.first} expected #{expected[bad.first]} got #{rows[bad.first]}"
    end
  end
end

PowerShell148.run if $PROGRAM_NAME == __FILE__
