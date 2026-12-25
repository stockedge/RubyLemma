# frozen_string_literal: true

require "digest"
require "open3"
require "tmpdir"

module VBScript151
  module_function
  ROOT = File.expand_path("..", __dir__)
  MUTANTS = [["ByRef balance","ByVal balance"],
    ["nextValue > 200","nextValue >= 200"],
    ["IsNull(item)","IsEmpty(item)"],
    [" + CLng(n)"," - CLng(n)"],
    ["failure = Err.Number","failure = 0"],
    ["CInt(CLng(balance) + CLng(n))","CLng(balance) + CLng(n)"]].freeze

  def read(path)
    File.binread(File.join(ROOT,path)).gsub("\r\n","\n")
  end

  def command(*args, input: "")
    out, err, status = Open3.capture3(*args, stdin_data: input, chdir: ROOT)
    raise "#{args.first} failed #{err[0,300]} #{out[0,160]}" unless status.success? && err.empty?
    out.gsub("\r\n","\n")
  end

  def lean(expr)
    text = read("tools/ml50_vbscript.lean.in") + "\n#eval #{expr}\n"
    command("lake","env","lean","--stdin",input: text)
  end

  def lower(src)
    raise "ASCII only" unless src.ascii_only?
    m = /^  ElseIf nextValue > (0|[1-9]\d{0,3}) Then$/.match(src)
    raise "invalid threshold" unless m
    threshold = m[1].to_i
    generated = lean("IO.println (ML50.ExtendedIR.VBScript.emit #{threshold})")
    canonical = generated.sub("#{threshold} < nextValue","nextValue > #{threshold}")
    raise "unsupported syntax" unless src == canonical && generated != src
    [threshold,m.offset(1),generated]
  end

  def oracle(limit)
    inputs = [[0,0],[1,nil],[11,0],[11,-1],[8,12],[8,:bad],[3,-32769],[3,-32768],
              [2,-1],[2,0],[2,1],[2,199],[2,200],[2,201],[2,32767],[3,32768]]
    balances = [-32768,-32767,-200,-1,0,1,199,200,201,32766,32767]
    inputs.product(balances).map do |(tag,x),b|
      status = if x.nil?
                 "null"
               elsif x == :bad
                 "input13"
               elsif !(-32768..32767).cover?(x)
                 "input6"
               elsif !(-32768..32767).cover?(b+x)
                 "sum6"
               elsif b+x > limit
                 "limit"
               else
                 b += x
                 "ok"
               end
      "#{tag} #{status} #{b} 2"
    end
  end

  def observe(host, code)
    driver = read("test/fixtures/ml50/vbscript151/driver.vbs")
    text = "Option Explicit\n" + code + "\n" + driver
    win = ENV.fetch("SystemRoot")
    out = case host
          when "wsh"
            Dir.mktmpdir do |dir|
              path = File.join(dir,"probe.vbs")
              File.binwrite(path,(text + "\nWScript.StdOut.Write Observe()\n").gsub("\n","\r\n"))
              command(File.join(win,"System32/cscript.exe"),"//B","//Nologo","//T:30",path)
            end
          when "com"
            ps = File.join(win,"SysWOW64/WindowsPowerShell/v1.0/powershell.exe")
            command(ps,"-NoProfile","-NonInteractive","-Command",read("tools/ml50_vbscript_com.ps1"),input:text)
          else raise "unknown host"
          end
    rows = out.strip.lines.map(&:chomp)
    raise "incomplete execution" unless rows.size == 176 && rows.all? { |r| r.match?(/\A\d+ [a-z]+\d* -?\d+ \d+\z/) }
    rows
  end

  def run(host)
    src = read("test/fixtures/ml50/vbscript151/charge.vbs")
    limit, span, generated = lower(src)
    expected = oracle(limit)
    raise "model mismatch" unless lean("cases151 #{limit}").lines.map(&:chomp) == expected
    puts [host,limit,*span].join(" ")
    [src,generated].each do |code|
      rows = observe(host,code)
      raise "native mismatch" unless rows == expected
      puts [Digest::SHA256.hexdigest(code),rows.size,Digest::SHA256.hexdigest(rows.join("\n"))].join(" ")
    end
    MUTANTS.each do |from,to|
      rows = observe(host,src.sub(from,to))
      changed = rows.each_index.select { |i| rows[i] != expected[i] }
      raise "survived #{to}" if changed.empty?
      i = changed.first
      puts "#{from} #{changed.size} row #{i} expected #{expected[i]} observed #{rows[i]}"
    end
  end
end

VBScript151.run(ARGV.fetch(0,"wsh")) if $PROGRAM_NAME == __FILE__
