# frozen_string_literal: true
require "digest"
require "json"
require "open3"
require "tmpdir"

module DLang152
  module_function
  ROOT = File.expand_path("..", __dir__)
  FIX = File.join(ROOT,"test/fixtures/ml50/d152")
  MAX = 2**32 - 1
  VALUES = [0,1,2,2**31-1,2**31,MAX-1,MAX].freeze
  MUTANTS = [
    ["next < amount","next <= amount"],
    ["lo > hi","lo >= hi"],
    ["hi > items.length","hi >= items.length"],
    ["amount + x","amount - x"],
    ["items[lo .. hi]","items[0 .. hi]"],
    ['Exception("overflow")','Exception("range")']
  ].freeze

  def read(name)
    File.binread(File.join(FIX,name)).gsub("\r\n","\n")
  end

  def command(*args, dir: ROOT, input: "")
    out, err, status = Open3.capture3(*args,stdin_data: input,chdir: dir)
    raise "#{args.first} failed #{err[0,400]} #{out[0,150]}" unless status.success?
    out.gsub("\r\n","\n")
  end

  def lean(src)
    command("lake","env","lean","--stdin",input:src)
  end

  def generated
    lean("import ML50.DLang\n#eval IO.println ML50.ExtendedIR.DLang.emit\n")
  end

  def validate(src, emitted)
    canonical = emitted.sub("amount > next","next < amount")
                       .sub("hi < lo || items.length < hi","lo > hi || hi > items.length")
    raise "unsupported syntax" unless src == canonical && src != emitted
  end

  def declarations(json)
    raise "module" unless json.length == 1 && json.first["name"] == "invoice"
    records = json.first.fetch("members").select { |m| m["name"] == "Invoice" }
    raise "struct" unless records.size == 1 && records.first["kind"] == "struct"
    members = records.first.fetch("members")
    raise "fields" unless members.map { |m| m["name"] } == %w[base items quote]
    base, items, method = members
    raise "field type" unless base["type"] == "uint" && items["type"] == "const(uint)[]"
    raise "method" unless method["kind"] == "function" && method.fetch("type").include?("uint") &&
      method.fetch("parameters").map { |p| p["name"] } == %w[lo hi] &&
      method.fetch("line") == 7 && method.fetch("endline") == 18
    method.slice("name","type","line","char","endline","endchar","parameters")
  end

  def domain
    VALUES.product(VALUES,(0..5).to_a,(0..5).to_a)
  end

  def reference
    domain.map do |base,mid,lo,hi|
      next "range" unless lo <= hi && hi <= 4
      exact = base + [0,mid,1,MAX][lo...hi].sum
      exact > MAX ? "overflow" : "ok #{exact}"
    end
  end

  def model
    driver = File.read(File.join(ROOT,"tools/ml50_dlang.lean.in"))
    rows = lean(driver).lines.map(&:chomp)
    raise "model mismatch" unless rows.size == 1764 && rows == reference
    rows
  end

  def compare(dir, compiler, code, expected, mutant: false)
    File.binwrite(File.join(dir,"invoice.d"),code)
    command(compiler,"-boundscheck=on",(compiler == "dmd" ? "-ofrunner" : "-of=runner"),"runner.d","invoice.d",dir:dir)
    actual = command("./runner",dir:dir).lines.map(&:chomp)
    raise "incomplete execution" unless actual.length == expected.length &&
      actual.all? { |r| r.match?(/\A(?:ok \d+|range|overflow)\z/) }
    i = actual.each_index.find { |j| expected[j] != actual[j] }
    puts [compiler,Digest::SHA256.hexdigest(code),Digest::SHA256.hexdigest(actual.join("\n"))].join(" ")
    if i
      msg = "#{domain[i].inspect} expected #{expected[i]} observed #{actual[i]}"
      raise msg unless mutant
      puts msg
    elsif mutant
      raise "survived"
    end
  end

  def native
    src = read("invoice.d")
    emitted = generated
    validate(src,emitted)
    expected = model
    Dir.mktmpdir do |dir|
      File.binwrite(File.join(dir,"invoice.d"),src)
      File.binwrite(File.join(dir,"runner.d"),read("runner.d"))
      {"dmd"=>"2.109.1","ldc2"=>"1.39.0"}.each do |compiler,version|
        info = command(compiler,"--version")
        raise "version" unless info.lines.first.to_s.include?(version)
        puts info.lines.first
        if compiler == "dmd"
          command("dmd","-o-","-Xfdecls.json","invoice.d",dir:dir)
          puts JSON.generate(declarations(JSON.parse(File.read(File.join(dir,"decls.json")))))
        end
        [src,emitted].each { |code| compare(dir,compiler,code,expected) }
        MUTANTS.each do |from,to|
          raise "inactive mutation" unless src.scan(from).size == 1
          compare(dir,compiler,src.sub(from,to),expected,mutant:true)
        end
      end
    end
  end
end

DLang152.native if $PROGRAM_NAME == __FILE__
