# frozen_string_literal: true

require "action_controller"
require "active_record"
require_relative "../../../../tools/ml50_relational"
require "digest"
require "json"
require "prism"
require "rack/mock"
require_relative "ruby/authorization"
require_relative "ruby/accounting"
NATIVE_QUOTE = ARGV.first == "--native-quote"
ARGV.shift if NATIVE_QUOTE
abort "native quote requires a service and a library" if NATIVE_QUOTE && !(2..3).cover?(ARGV.size)
require File.realpath(ARGV.fetch(0))

# The default probe observes the ABI separately from the Ruby quote.
class NativeFeeObservation
  def initialize(path, dependency = nil)
    require "fiddle"
    path = File.realpath(path).tr("\\", "/")
    @report = { library_path: path, library_sha256: Digest::SHA256.file(path).hexdigest, calls: [] }
    if dependency
      # This child has its own loader state. Windows needs the linked DLL
      # loaded before the forwarding library is opened.
      @dependency = Fiddle.dlopen(File.realpath(dependency))
      @report[:dependency_sha256] = Digest::SHA256.file(dependency).hexdigest
    end
    @handle = Fiddle.dlopen(path)
    symbol = @handle["ml50_fee_v1"]
    @fee = Fiddle::Function.new(symbol, [Fiddle::TYPE_UINT, Fiddle::TYPE_VOIDP], Fiddle::TYPE_INT)
    @report[:loaded_module_path] = loaded_module_path(symbol)
    @report[:loaded_module_sha256] = Digest::SHA256.file(@report.fetch(:loaded_module_path)).hexdigest
    @output = Fiddle::Pointer.malloc(4, Fiddle::RUBY_FREE)
  end

  attr_reader :report

  def observe(role, amount)
    @output[0, 4] = [0xA5A5A5A5].pack("L")
    status = @fee.call(amount, @output)
    value = @output[0, 4].unpack1("L")
    @report[:calls] << [role, amount, status, value]
    [status, value]
  end

  def quote_fee(role, amount)
    status, value = observe(role, amount)
    if amount == 751
      # #191 rejects this input, while #95 still requires the full fee.
      raise "invalid native range response" unless status == 1 && value == 0xA5A5A5A5
      return FeeService.fee(amount)
    end
    raise "invalid native fee response" unless status.zero? && value != 0xA5A5A5A5

    value
  end

  def loaded_module_path(symbol)
    if Gem.win_platform?
      kernel = Fiddle.dlopen("kernel32.dll")
      get_module = Fiddle::Function.new(kernel["GetModuleHandleExW"],
                                        [Fiddle::TYPE_LONG, Fiddle::TYPE_VOIDP, Fiddle::TYPE_VOIDP], Fiddle::TYPE_INT)
      get_filename = Fiddle::Function.new(kernel["GetModuleFileNameW"], [Fiddle::TYPE_VOIDP, Fiddle::TYPE_VOIDP, Fiddle::TYPE_LONG], Fiddle::TYPE_LONG)
      module_pointer = Fiddle::Pointer.malloc(Fiddle::SIZEOF_VOIDP, Fiddle::RUBY_FREE)
      # FROM_ADDRESS | UNCHANGED_REFCOUNT binds the module lookup to the
      # address of the exact symbol resolved from the opened Fiddle handle.
      loaded = get_module.call(0x6, symbol, module_pointer)
      raise "loaded native symbol module not found" unless loaded == 1
      handle = Fiddle::Pointer.new(module_pointer[0, Fiddle::SIZEOF_VOIDP].unpack1("J"))

      buffer = Fiddle::Pointer.malloc(65_536, Fiddle::RUBY_FREE)
      size = get_filename.call(handle, buffer, 32_768)
      raise "loaded native module path unavailable" unless size.between?(1, 32_767)

      buffer[0, size * 2].force_encoding("UTF-16LE").encode("UTF-8").tr("\\", "/")
    else
      process = Fiddle.dlopen(nil)
      dladdr = Fiddle::Function.new(process["dladdr"], [Fiddle::TYPE_VOIDP, Fiddle::TYPE_VOIDP], Fiddle::TYPE_INT)
      info = Fiddle::Pointer.malloc(Fiddle::SIZEOF_VOIDP * 4, Fiddle::RUBY_FREE)
      raise "loaded native symbol module not found" unless dladdr.call(symbol, info) == 1

      filename = info[0, Fiddle::SIZEOF_VOIDP].unpack1("J")
      raise "loaded native module path unavailable" if filename.zero?

      Fiddle::Pointer.new(filename).to_s.force_encoding("UTF-8").tr("\\", "/")
    end
  ensure
    kernel&.close
  end

  def close
    @handle.close
    @dependency&.close
  end
end

class PaymentsController < ActionController::API
  NATIVE = NativeFeeObservation.new(ARGV[1], ARGV[2]) if ARGV[1]

  def quote
    body = request.request_parameters
    role, amount = body.values_at("role", "amount")
    unless role.is_a?(Integer) && amount.is_a?(Integer) && (0..3).cover?(role) && (0..751).cover?(amount)
      return head :unprocessable_content
    end

    allowed = RubyDogfood::Authorization.allowed?(role, amount)
    approved = RubyDogfood::Authorization.approved?(role, amount, allowed)
    fee = if NATIVE_QUOTE
            NATIVE.quote_fee(role, amount)
          else
            ruby_fee = FeeService.fee(amount)
            NATIVE.observe(role, amount) if defined?(NATIVE)
            ruby_fee
          end
    net = RubyDogfood::Accounting.net(amount, approved, fee)
    render json: [role, amount, allowed ? 1 : 0, approved ? 1 : 0, fee, net]
  end
end

routes = ActionDispatch::Routing::RouteSet.new
routes.draw { post "/quote", to: PaymentsController.action(:quote) }
client = Rack::MockRequest.new(routes)
post = lambda do |role, amount|
  client.post("/quote", "CONTENT_TYPE" => "application/json", input: JSON.generate(role: role, amount: amount))
end

methods = [RubyDogfood::Authorization.method(:allowed?), RubyDogfood::Authorization.method(:approved?),
           FeeService.method(:fee), RubyDogfood::Accounting.method(:net)]
methods << PaymentsController::NATIVE.method(:quote_fee) if NATIVE_QUOTE
methods << PaymentsController::NATIVE.method(:observe) if defined?(PaymentsController::NATIVE)
events = []
current = nil
sources = {}
traces = methods.map do |method|
  path, line = method.source_location
  parsed = Prism.parse_file(path)
  abort "invalid Ruby source" unless parsed.success?
  node = parsed.value.breadth_first_search do |candidate|
    candidate.is_a?(Prism::DefNode) && candidate.name == method.name && candidate.location.start_line == line
  end
  abort "method span missing" unless node
  entry = sources[method.name] = { file: File.basename(path), sha256: Digest::SHA256.file(path).hexdigest,
                                   lines: [line, node.location.end_line], source: node.slice, calls: 0 }
  trace = TracePoint.new(:call) do |event|
    next unless event.method_id == method.name

    entry[:calls] += 1
    current << event.method_id if current
  end
  trace.enable(target: method)
  trace
end

def snapshot(db)
  {
    items: db.execute("SELECT id, k, amount FROM items ORDER BY id"),
    tags: db.execute("SELECT id, k FROM tags ORDER BY id"),
    query: ML50::RelationalReplay.query(db, "")
  }
end

Dir.mktmpdir("rails-quote-") do |dir|
  path = File.join(dir, "frame.sqlite3")
  ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: path)
  writer = ActiveRecord::Base.connection.raw_connection
  writer.results_as_hash = false
  writer.execute_batch(ML50::RelationalReplay::SCHEMA)
  ML50::RelationalReplay.install(writer, [0, 1, 0, nil, 0, 0])
  reader = SQLite3::Database.new(path, readonly: true)
  reader.execute("PRAGMA read_uncommitted = 0")
  before = snapshot(reader)
  initial = writer.total_changes
  statements = []
  observing = true
  writer.trace { |sql| statements << sql if observing }

  decisions = JSON.parse($stdin.read).map do |role, amount|
    current = [role, amount]
    response = post.call(role, amount)
    events << current
    abort "unexpected status #{response.status}" unless response.status == 200
    JSON.parse(response.body)
  end
  traces.each(&:disable)
  invalid = [[-1, 1], [4, 1], [1, -1], [2, 752], ["1", 250], [2, 375.5], [2, 0xFFFFFFFF]]
  rejections = invalid.map { |pair| post.call(*pair).status }
  observing = false
  frame = { before: before, visible: snapshot(writer), durable: snapshot(reader),
            changes: writer.total_changes - initial, statements: statements,
            sqlite: SQLite3::SQLITE_VERSION, read_uncommitted: reader.get_first_value("PRAGMA read_uncommitted") }
  report = { decisions: decisions, sources: sources, rejections: rejections, database: frame }
  report[:method_events] = events
  if NATIVE_QUOTE
    report[:runtime] = {
      description: RUBY_DESCRIPTION, revision: RUBY_REVISION.to_s,
      executable_sha256: Digest::SHA256.file(RbConfig.ruby).hexdigest,
      gems: Gem.loaded_specs.sort.to_h.transform_values(&:full_name),
      sqlite: SQLite3::SQLITE_VERSION
    }
  end
  report[:native] = PaymentsController::NATIVE.report if defined?(PaymentsController::NATIVE)
  puts JSON.generate(report)
ensure
  PaymentsController::NATIVE.close if defined?(PaymentsController::NATIVE)
  reader&.close
  ActiveRecord::Base.connection_pool.disconnect!
end
