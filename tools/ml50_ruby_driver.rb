# frozen_string_literal: true

require "date"
require "json"
require "digest"
require "prism"
require "rbs"

module Ruby125
  PINS = {
    "leave.rb" => "4a7ad50380096387251bcb2f7a97cac455f3e523ce92a493d543d4c2326eaa90",
    "leave.rbs" => "6be64407835cd810799470fa068e42d50242d4e00496576a813358d43243ea96",
    "paid_leave.rb" => "103a07368c05b4bae4a1fdcebd6ad4ac4eba19597020d4f0456ab1ad4cfcead0",
    "paid_leave.rbs" => "0b14e660cbc7bd393056cef8fb3f29569cb3511bd47309522ca49f635140fdf6"
  }.freeze

  module_function

  def lower(path, sig)
    source, signature = [path, sig].map { |f| File.binread(f).gsub("\r\n", "\n") }
    tree = Prism.parse(source)
    raise ArgumentError, "parse" unless tree.success?
    decls = RBS::Parser.parse_signature(signature).last
    raise ArgumentError, "classes" unless tree.value.statements.body.map(&:name) == decls.map { |d| d.name.name }
    methods = []
    tree.value.statements.body.zip(decls).each do |owner, decl|
      raise ArgumentError, "method count" unless owner.body.body.size == decl.members.size
      owner.body.body.zip(decl.members).each do |node, member|
        raise ArgumentError, "bad declaration" unless node.is_a?(Prism::DefNode) && node.name == member.name
        raise ArgumentError, "ambiguous overload" unless member.overloads.size == 1
        type = member.overloads.fetch(0).method_type
        if node.name == :approve? && type.to_s != "(Integer amount) -> bool"
          raise ArgumentError, "invalid approval signature"
        end
        unless node.parameters.requireds.map(&:name) == type.type.required_positionals.map(&:name) &&
               (node.receiver ? :singleton : :instance) == member.kind
          raise ArgumentError, "RBS mismatch"
        end
        calls = []
        queue = [node.body]
        until queue.empty?
          child = queue.shift
          queue.concat(child.compact_child_nodes)
          next unless child.is_a?(Prism::CallNode)

          if owner.name == :LeaveQuote
            raise ArgumentError, "dynamic send" if %i[send public_send __send__].include?(child.name)
            raise ArgumentError, "exception" if child.name == :raise
            if child.receiver.is_a?(Prism::LocalVariableReadNode) && child.receiver.name == :policy &&
               child.name != :approve?
              raise ArgumentError, "unresolved policy method"
            end
          end
          calls << [child.name, child.location.start_offset, child.location.end_offset]
        end
        methods << { owner: owner.name, method: node.name, type: type.to_s, calls: calls,
                     span: [node.location.start_offset, node.location.end_offset] }
      end
    end
    [source, signature].zip([path, sig]).each do |s, file|
      raise ArgumentError, "unreviewed method or type" unless Digest::SHA256.hexdigest(s) == PINS.fetch(File.basename(file))
    end
    [methods, tree.value]
  end

  def parse
    methods, tree = lower("test/fixtures/ml50/ruby125/leave.rb", "test/fixtures/ml50/ruby125/leave.rbs")
    paid, = lower("import_examples/paid_leave.rb", "import_examples/paid_leave.rbs")
    cap = tree.statements.body.first.body.body.first.body.body.first.arguments.arguments.first.value
    statements = tree.statements.body.last.body.body.first.body.body
    fee = statements.fetch(4).value
    discount = statements.fetch(5)
    threshold = discount.predicate.arguments.arguments.first.value
    raise "inconsistent thresholds" unless cap == threshold
    { profile: "ruby40-leave/1", methods: methods, paid: paid,
      plan: [cap, fee.receiver.value, fee.arguments.arguments.first.arguments.arguments.first.value,
             discount.statements.body.first.value.value] }
  end

  def migration(numbers)
    require_relative "../lib/ml50/adapters"
    require_relative "../adapters/ml50/ruby/adapter"
    numbers.map do |n|
      s = "#{n} / 10"
      old = ML50::Adapters.parse_ruby_ast(s)
      value = ML50::AdapterSDK.eval_ir(old, {}, profile_id: "ruby_4")
      raise "legacy error" unless value.fetch("status") == "ok"
      builder = ML50RubyAdapter::Builder.new(s, ML50RubyAdapter.sha256(s))
      entry = ML50RubyAdapter::Parser.new(builder, s).parse(Prism.parse(s).value)
      lir = ML50RubyAdapter::Lowerer.new(builder.nodes, builder.symbols)
      lir.lower(entry)
      result = ML50RubyAdapter::Evaluator.new(lir.instructions, builder.symbols, 32).execute
      [n, value.fetch("value"), result.fetch("value"), n / 10]
    end
  end

  def guards
    singleton = Employee.new
    def singleton.approve?(_n) = true
    date = Date.new(2024, 2, 29)
    [[0, Object.new], [0, Class.new(Employee).new], [0, singleton], [1, []], [2, 1.0],
     [3, "1"], [4, nil], [5, Date.new(1500, 1, 1)], [6, "500"]].map do |idx, bad|
      args = [Employee.new, true, 10, 1, date, date, 20]
      args[idx] = bad
      begin
        LeaveQuote.quote(*args)
        raise "unsupported input accepted"
      rescue ArgumentError
        [idx, bad.equal?(singleton) ? "singleton" : bad.class.name || "subclass"]
      end
    end
  end

  def policy
    date = Date.new(2024, 1, 1)
    (-1..3).to_a.product((-1..1001).to_a).map do |role, amount|
      actor = role == 2 ? Manager.new : Employee.new
      enabled = [1,2].include?(role) && amount.between?(1,1000)
      ok, grant, _, _, fee = LeaveQuote.quote(actor, enabled, 1, 0, date, date, amount)
      [role, amount, ok, ok == 1 ? fee : 0, grant, grant == 1 ? amount + fee : 0]
    end
  end
end

abort "wrong Ruby runtime" unless [RUBY_ENGINE, RUBY_VERSION, Prism::VERSION, RBS::VERSION, Date::VERSION] ==
                                   %w[ruby 4.0.10 1.8.2 3.10.0 3.5.1]
case ARGV[0]
when "parse" then puts JSON.generate(Ruby125.parse)
when "ir" then puts JSON.generate(Ruby125.migration(JSON.parse(STDIN.read)))
when "reject"
  begin
    Ruby125.lower(ARGV[1], ARGV[2])
    abort "unexpected acceptance"
  rescue ArgumentError => e
    puts e.message
  end
else
  require_relative "../import_examples/paid_leave"
  load File.expand_path(ARGV.fetch(1))
  case ARGV[0]
  when "guards" then puts JSON.generate(Ruby125.guards)
  when "policy" then Ruby125.policy.each { |row| puts JSON.generate(row) }
  when "run"
    JSON.parse(STDIN.read).each do |m,f,t,u,y,a,b,z,c,d,n|
      actor = [Employee, Manager].fetch(m).new
      flag = [nil, false, true, 0, ""].fetch(f)
      puts LeaveQuote.quote(actor, flag, t, u, Date.new(y,a,b), Date.new(z,c,d), n).join(" ")
    end
  else abort "unknown mode"
  end
end
