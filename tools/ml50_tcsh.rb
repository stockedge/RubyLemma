# frozen_string_literal: true

require "digest"
require "open3"
require "tmpdir"

module Tcsh154
  module_function
  ROOT = File.expand_path("..",__dir__)
  FILES = ["base.txt","two words.txt",".private.txt","*.txt","note.bin","extra.txt","absent.txt"].freeze
  NUMBERS = [-100000,-1,0,1,2,3,4,5,10,100000].freeze
  MUTANTS = [
    ["( *.txt )",'( "*.txt" )'],
    ["$argv[2] * 3","$argv[2] * 2"],
    ["$rc != 0","$rc == 0"],
    ["$score >= 10","$score > 10"],
    ['set rc = $status','set rc = 0'],
    ['set target = "$argv[1]"','set target = "base.txt"']
  ].freeze

  def read(path)
    File.binread(File.join(ROOT,path)).gsub("\r\n","\n")
  end

  def source
    read("test/fixtures/ml50/tcsh154/decision.csh")
  end

  def lean(expr)
    driver = read("tools/ml50_tcsh.lean.in")
    out, err, status = Open3.capture3("lake","env","lean","--stdin",
      stdin_data: driver + "\n#eval #{expr}\n", chdir: ROOT)
    raise err + out[0,300] unless status.success? && err.empty?
    out.gsub("\r\n","\n")
  end

  def lower(src)
    raise "ASCII only" unless src.ascii_only?
    m = /^if \( \$score >= (0|[1-9]\d{0,4}) \) then$/.match(src)
    raise "unsupported threshold" unless m
    t = m[1].to_i
    generated = lean("IO.println (ML50.ExtendedIR.Tcsh.emit #{t})")
    canonical = generated.sub("#{t} <= $score") { "$score >= #{t}" }
    raise "unsupported syntax" unless src == canonical && src != generated
    [t,m.offset(1),generated]
  end

  def layouts
    [false,true].repeated_permutation(3).map do |bits|
      [FILES[0],FILES[2],FILES[4]] + [FILES[1],FILES[3],FILES[5]].zip(bits).filter_map { |f,b| f if b }
    end
  end

  def oracle(t)
    layouts.flat_map do |files|
      hits = files.count { |f| File.fnmatch?("*.txt",f) }
      FILES.product(NUMBERS).map do |f,x|
        present = files.include?(f)
        value = hits + x + x + x
        exit_code = !present ? 4 : value < t ? 2 : 0
        "#{f} #{hits} #{present ? 0 : 1} #{value}|#{exit_code}"
      end
    end
  end

  def model(t)
    rows = lean("cases154 #{t}").lines.map(&:chomp)
    raise "model mismatch" unless rows.size == 560 && rows == oracle(t)
    rows
  end

  def execute(code)
    layouts.flat_map do |files|
      Dir.mktmpdir do |dir|
        files.each { |name| File.binwrite(File.join(dir,name),"fixture\n") }
        File.binwrite(File.join(dir,"decision.csh"),code)
        env = {"PATH"=>"/usr/bin:/bin","HOME"=>dir,"LC_ALL"=>"C"}
        FILES.product(NUMBERS).map do |name,n|
          out,err,status = Open3.capture3(env,"/usr/bin/tcsh","-f","./decision.csh",name,n.to_s,
                                         chdir:dir,unsetenv_others:true)
          raise "bad exit #{err}" unless [0,2,4].include?(status.exitstatus) && err.empty?
          raise "malformed output" unless out.match?(/\A[^\n]+ \d+ [01] -?\d+\n\z/)
          "#{out.chomp}|#{status.exitstatus}"
        end
      end
    end
  end

  def native
    version,status = Open3.capture2e("/usr/bin/tcsh","--version")
    raise "tcsh version" unless status.success? && version.match?(/\Atcsh 6\.24\.10\b/)
    puts version
    t,span,generated = lower(source)
    p [t,span]
    rows = model(t)
    [source,generated].each do |code|
      actual = execute(code)
      raise "native mismatch" unless actual == rows
      puts [Digest::SHA256.hexdigest(code),actual.size,Digest::SHA256.hexdigest(actual.join("\n"))].join(" ")
    end
    MUTANTS.each do |from,to|
      raise "mutation site" unless source.scan(from).length == 1
      actual = execute(source.sub(from) { to })
      i = actual.each_index.find { |j| actual[j] != rows[j] }
      raise "survived #{to}" unless i
      puts "#{to} row #{i} expected #{rows[i]} observed #{actual[i]}"
    end
  end
end

Tcsh154.native if $PROGRAM_NAME == __FILE__
