# frozen_string_literal: true
require "strscan"
require "open3"
require "tmpdir"
require "digest"

module Lisp149
  module_function
  ROOT = File.expand_path("..", __dir__)
  IR = Data.define(:threshold, :first, :last)
  Token = Data.define(:value, :first, :last)

  def read(path)
    File.binread(File.join(ROOT,path)).gsub("\r\n","\n")
  end

  def parse(src)
    raise "source bounds" unless src.ascii_only? && src.bytesize <= 2048
    scanner = StringScanner.new(src)
    stack = [[]]
    until scanner.eos?
      next if scanner.skip(/[ \t\n]+/)
      from = scanner.pos
      if scanner.scan(/\(/)
        raise "nesting" if stack.length > 20
        stack.push([])
      elsif scanner.scan(/\)/)
        raise "unmatched" if stack.length == 1
        form = stack.pop
        stack.last << form
      elsif (atom = scanner.scan(/[a-z0-9+>=-]+/))
        stack.last << Token.new(atom,from,scanner.pos)
      else
        raise "unsupported reader syntax"
      end
    end
    raise "single form" unless stack.length == 1 && stack.first.length == 1
    stack.first.first
  end

  def strip_spans(tree)
    tree.is_a?(Token) ? tree.value : tree.map { |x| strip_spans(x) }
  end

  def command(*args, input: "", dir: ROOT)
    out, err, status = Open3.capture3(*args, chdir: dir, stdin_data: input)
    raise "failed #{args.first} #{err[0,300]}" unless status.success?
    out.gsub("\r\n","\n")
  end

  def lean(expr)
    command("lake","env","lean","--stdin",input: read("tools/ml50_lisp.lean.in") + "\n#eval #{expr}\n")
  end

  def lower(src)
    tree = parse(src)
    node = tree.is_a?(Array) && tree[3]
    [1,0,1].each { |i| node = node.is_a?(Array) && node[i] }
    raise "expected threshold" unless node.is_a?(Token) && node.value.match?(/\A(?:0|[1-9][0-9]{0,3})\z/)
    ir = IR.new(node.value.to_i,node.first,node.last)
    generated = lean("IO.println (ML50.ExtendedIR.CommonLisp.emit #{ir.threshold})")
    canonical = generated.gsub("seed","limit")
    raise "unsupported AST" unless strip_spans(tree) == strip_spans(parse(canonical))
    [ir, generated]
  end

  def oracle(threshold)
    values = [nil,-2**100,-1,0,1,9,10,2**100]
    lists = [[]] + values.product(values,values)
    [nil,0,:member].product(lists).map do |role,xs|
      n = xs.compact.sum
      "#{!role.nil? && n >= threshold ? 1 : 0} #{n}"
    end
  end

  def execute(src)
    Dir.mktmpdir do |dir|
      File.binwrite(File.join(dir,"rule.lisp"),src)
      File.binwrite(File.join(dir,"driver.lisp"),read("test/fixtures/ml50/lisp149/driver.lisp"))
      rows = command("sbcl","--noinform","--disable-debugger","--script","driver.lisp",dir:dir).lines.map(&:chomp)
      raise "invalid trace" unless rows.size == 1539 && rows.all? { |s| s.match?(/\A[01] -?\d+\z/) }
      rows
    end
  end

  def run
    original = read("test/fixtures/ml50/lisp149/rule.lisp")
    ir, generated = lower(original)
    rows = oracle(ir.threshold)
    raise "model mismatch" unless lean("cases149 #{ir.threshold}").lines.map(&:chomp) == rows
    puts command("sbcl","--version")
    [original,generated].each do |src|
      raise "native mismatch" unless execute(src) == rows
      puts [Digest::SHA256.hexdigest(src),Digest::SHA256.hexdigest(rows.join("\n"))].join(" ")
    end
    [["(>= total limit)", "(> total limit)"], ["(+ total", "(- total"],
     ["(and role", "(and (not role)"], ["(1+ limit)", "limit"],
     ["limit)) total)", "limit)) 0)"]].each do |from,to|
      raise "inactive mutation" unless original.scan(from).size == 1
      actual = execute(original.sub(from,to))
      i = rows.each_index.find { |k| actual[k] != rows[k] }
      raise "survived #{to}" unless i
      puts "#{to} row #{i} expected #{rows[i]} observed #{actual[i]}"
    end
  end
end

Lisp149.run if $PROGRAM_NAME == __FILE__
