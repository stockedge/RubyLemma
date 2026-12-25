# frozen_string_literal: true

require "fileutils"
require "json"
require "monitor"
require "socket"

# Engine-side runtime used only inside the isolated subprocess for W-RF01.3.
# It provides network denial, a file-backed isolated transactional database, and
# the minimal Rails-compatible record/controller surface needed to execute the
# neutral consumer and rails_example pure-Ruby fixtures without network access.
module NeutralRuntime
  class NetworkDisabledError < StandardError; end
  class ConfigurationError < StandardError; end

  module Network
    class << self
      attr_accessor :attempts

      def reset_attempts!
        self.attempts = 0
      end

      def denied!
        self.attempts = (attempts || 0) + 1
        raise NetworkDisabledError, "network access is disabled in the isolated neutral rails demo"
      end
    end
  end

  module_function

  def install_network_denial!
    Network.reset_attempts!
    return if @network_denial_installed

    tcpsocket = class << TCPSocket
      def new(*)
        NeutralRuntime::Network.denied!
      end

      def open(*)
        NeutralRuntime::Network.denied!
      end
    end
    _ = tcpsocket
    udpsocket = class << UDPSocket
      def new(*)
        NeutralRuntime::Network.denied!
      end
    end
    _ = udpsocket
    if defined?(Socket)
      socket_class = class << Socket
        def tcp(*)
          NeutralRuntime::Network.denied!
        end

        def udp(*)
          NeutralRuntime::Network.denied!
        end
      end
      _ = socket_class
    end
    @network_denial_installed = true
  end

  def database
    @database || raise(ConfigurationError, "isolated database is not initialized")
  end

  def init_database!(path)
    @database = Database.new(path)
  end

  def deep_stringify(value)
    case value
    when Hash
      value.each_with_object({}) { |(key, item), out| out[key.to_s] = deep_stringify(item) }
    when Array
      value.map { |item| deep_stringify(item) }
    when Symbol
      value.to_s
    when String, Integer, Float, TrueClass, FalseClass, NilClass
      value
    else
      value.to_s
    end
  end

  def deep_copy(value)
    JSON.parse(JSON.generate(value))
  end

  def delta(before, after)
    tables = (before.keys | after.keys).sort
    tables.each_with_object({}) do |table, out|
      before_rows = Array(before[table]).to_h { |row| [row.fetch("id").to_s, row] }
      after_rows = Array(after[table]).to_h { |row| [row.fetch("id").to_s, row] }
      inserted = (after_rows.keys - before_rows.keys).length
      deleted = (before_rows.keys - after_rows.keys).length
      updated = (before_rows.keys & after_rows.keys).count do |key|
        JSON.generate(before_rows.fetch(key)) != JSON.generate(after_rows.fetch(key))
      end
      next if inserted.zero? && updated.zero? && deleted.zero?

      out[table] = { "inserted" => inserted, "updated" => updated, "deleted" => deleted }
    end
  end

  def subset?(expected, observed)
    case expected
    when Hash
      return false unless observed.is_a?(Hash)

      expected.all? do |key, value|
        observed.key?(key.to_s) && subset?(value, observed.fetch(key.to_s))
      end
    when Array
      return false unless observed.is_a?(Array)

      expected.each_with_index.all? { |value, index| subset?(value, observed[index]) }
    else
      expected == observed
    end
  end

  def row_matches?(expected, observed)
    return false unless expected.is_a?(Hash) && observed.is_a?(Hash)

    expected.all? { |key, value| observed.key?(key.to_s) && observed.fetch(key.to_s) == value }
  end

  class Database
    attr_reader :path

    def initialize(path)
      @path = File.expand_path(path)
      @monitor = Monitor.new
      @tables = load_existing
      @effects = []
      persist! unless File.file?(@path)
    end

    def reset!(tables)
      @monitor.synchronize do
        @tables = NeutralRuntime.deep_stringify(NeutralRuntime.deep_copy(tables))
        @effects = []
        persist!
      end
    end

    def snapshot
      @monitor.synchronize { NeutralRuntime.deep_copy(@tables) }
    end

    def effects
      @monitor.synchronize { @effects.dup }
    end

    def clear_effects!
      @monitor.synchronize { @effects = [] }
    end

    def transaction
      @monitor.synchronize do
        saved = NeutralRuntime.deep_copy(@tables)
        effect_length = @effects.length
        @effects << "transaction_begin"
        begin
          result = yield
          @effects << "transaction_commit"
          persist!
          result
        rescue Exception => error # rubocop:disable Lint/RescueException
          @tables = saved
          @effects = @effects[0...effect_length] + ["transaction_begin", "transaction_rollback"]
          persist!
          raise error
        end
      end
    end

    def insert(table, attributes)
      @monitor.synchronize do
        rows = (@tables[table.to_s] ||= [])
        row = NeutralRuntime.deep_stringify(attributes)
        if row["id"].nil?
          max_id = rows.map { |item| item["id"].to_i }.max || 0
          row["id"] = max_id + 1
        end
        rows << row
        @effects << "insert:#{table}"
        persist!
        NeutralRuntime.deep_copy(row)
      end
    end

    def update(table, id, attributes)
      @monitor.synchronize do
        rows = (@tables[table.to_s] ||= [])
        index = rows.index { |item| item["id"].to_s == id.to_s }
        return nil unless index

        merged = NeutralRuntime.deep_stringify(attributes).merge("id" => rows[index]["id"])
        rows[index] = merged
        @effects << "update:#{table}"
        persist!
        NeutralRuntime.deep_copy(merged)
      end
    end

    def find(table, id)
      @monitor.synchronize do
        row = Array(@tables[table.to_s]).find { |item| item["id"].to_s == id.to_s }
        row && NeutralRuntime.deep_copy(row)
      end
    end

    def find_by(table, conditions)
      @monitor.synchronize do
        wanted = NeutralRuntime.deep_stringify(conditions)
        row = Array(@tables[table.to_s]).find do |item|
          wanted.all? { |key, value| item[key] == value }
        end
        row && NeutralRuntime.deep_copy(row)
      end
    end

    def all(table)
      @monitor.synchronize { NeutralRuntime.deep_copy(Array(@tables[table.to_s])) }
    end

    def count(table)
      @monitor.synchronize { Array(@tables[table.to_s]).length }
    end

    private

    def load_existing
      return {} unless File.file?(@path)

      parsed = JSON.parse(File.binread(@path))
      parsed.is_a?(Hash) ? parsed : {}
    rescue JSON::ParserError
      {}
    end

    def persist!
      FileUtils.mkdir_p(File.dirname(@path))
      File.binwrite(@path, JSON.generate(@tables))
    end
  end
end

module ActiveRecord
  class RecordNotFound < StandardError; end

  class Relation
    include Enumerable

    def initialize(klass, rows)
      @klass = klass
      @rows = rows
    end

    def each(&block)
      records.each(&block)
    end

    def to_a
      records.dup
    end

    def count
      @rows.length
    end

    def first
      records.first
    end

    def pluck(*columns)
      @rows.map do |row|
        if columns.length == 1
          row[columns.first.to_s]
        else
          columns.map { |column| row[column.to_s] }
        end
      end
    end

    private

    def records
      @records ||= @rows.map { |row| @klass.send(:instantiate, row) }
    end
  end

  class Base
    class << self
      attr_writer :table_name, :abstract_class

      def abstract_class?
        !!@abstract_class
      end

      def table_name
        @table_name ||= begin
          base = name.to_s.split("::").last
          base.gsub(/([a-z\d])([A-Z])/, '\1_\2').downcase + "s"
        end
      end

      def transaction(&block)
        NeutralRuntime.database.transaction(&block)
      end

      def create!(attributes)
        row = NeutralRuntime.database.insert(table_name, attributes)
        instantiate(row)
      end

      def find(id)
        row = NeutralRuntime.database.find(table_name, id)
        raise RecordNotFound, "#{name} not found" unless row

        instantiate(row)
      end

      def find_by(conditions = nil, **keywords)
        wanted = conditions || keywords
        row = NeutralRuntime.database.find_by(table_name, wanted)
        row ? instantiate(row) : nil
      end

      def where(conditions = {})
        wanted = NeutralRuntime.deep_stringify(conditions)
        rows = NeutralRuntime.database.all(table_name).select do |row|
          wanted.all? { |key, value| row[key] == value }
        end
        Relation.new(self, rows)
      end

      def all
        Relation.new(self, NeutralRuntime.database.all(table_name))
      end

      def count
        NeutralRuntime.database.count(table_name)
      end

      def instantiate(row)
        record = allocate
        record.send(:assign_row, row)
        record
      end
    end

    attr_reader :attributes

    def initialize(attributes = {})
      @attributes = NeutralRuntime.deep_stringify(attributes)
    end

    def id
      @attributes["id"]
    end

    def [](key)
      @attributes[key.to_s]
    end

    def update!(attrs)
      merged = @attributes.merge(NeutralRuntime.deep_stringify(attrs))
      row = NeutralRuntime.database.update(self.class.table_name, id, merged)
      raise ActiveRecord::RecordNotFound, "#{self.class.name} not found" unless row

      assign_row(row)
      self
    end

    def reload
      row = NeutralRuntime.database.find(self.class.table_name, id)
      raise ActiveRecord::RecordNotFound, "#{self.class.name} not found" unless row

      assign_row(row)
      self
    end

    def method_missing(name, *args)
      text = name.to_s
      if text.end_with?("=") && args.length == 1
        @attributes[text.delete_suffix("=")] = args.first
      elsif @attributes.key?(text)
        @attributes[text]
      else
        super
      end
    end

    def respond_to_missing?(name, include_private = false)
      @attributes.key?(name.to_s) || name.to_s.end_with?("=") || super
    end

    private

    def assign_row(row)
      @attributes = NeutralRuntime.deep_stringify(row)
    end
  end
end


module NeutralRuntime
  # Minimal ActionController::API-compatible surface for the neutral consumer.
  class ApiController
    Response = Data.define(:status, :body)
    class DoubleRenderError < StandardError; end
    STATUS_CODES = {
      ok: 200, created: 201, bad_request: 400, unauthorized: 401, forbidden: 403,
      not_found: 404, conflict: 409, unprocessable_entity: 422, unprocessable_content: 422
    }.freeze

    class IndifferentParams < Hash
      def initialize(hash)
        super()
        hash.each { |key, value| store(key.to_s, value) }
      end

      def [](key) = super(key.to_s)
      def key?(key) = super(key.to_s)
      def fetch(key, *default, &block) = super(key.to_s, *default, &block)
    end

    class << self
      def rescue_from(*exception_classes, with:)
        rescue_handlers.unshift([exception_classes, with])
      end

      def before_action(callback_name)
        before_callbacks << callback_name
      end

      def skip_before_action(callback_name, only: nil)
        skipped_callbacks << [callback_name, only&.map(&:to_sym)]
      end

      def rescue_handlers = (@rescue_handlers ||= [])
      def before_callbacks = (@before_callbacks ||= [])
      def skipped_callbacks = (@skipped_callbacks ||= [])

      def action_methods
        public_instance_methods(true) - NeutralRuntime::ApiController.public_instance_methods(true)
      end

      def callback_chain_for(action)
        lineage = ancestors.grep(Class).select { |klass| klass <= NeutralRuntime::ApiController }.reverse
        lineage.each_with_object([]) do |klass, chain|
          chain.concat(klass.before_callbacks)
          klass.skipped_callbacks.each do |name, only|
            chain.delete(name) if only.nil? || only.include?(action)
          end
        end
      end

      def rescue_handler_for(error)
        ancestors.grep(Class).select { |klass| klass <= NeutralRuntime::ApiController }.each do |klass|
          klass.rescue_handlers.each do |exception_classes, handler|
            return handler if exception_classes.any? { |exception_class| error.is_a?(exception_class) }
          end
        end
        nil
      end
    end

    attr_reader :params, :last_rescued_exception_class

    def initialize(params: {}, current_user: nil)
      @params = IndifferentParams.new(params)
      @injected_current_user = current_user
      @response = nil
      @last_rescued_exception_class = nil
    end

    def dispatch(action_name)
      @last_rescued_exception_class = nil
      action = action_name.to_sym
      return Response.new(status: 404, body: { error: "unknown action" }) unless self.class.action_methods.include?(action)

      begin
        run_action_with_callbacks(action)
      rescue StandardError => error
        handler = self.class.rescue_handler_for(error)
        raise error unless handler

        @last_rescued_exception_class = error.class.name
        send(handler, error)
      end
      @response
    end

    private

    def run_action_with_callbacks(action)
      self.class.callback_chain_for(action).each do |callback_name|
        send(callback_name)
        return if @response
      end
      public_send(action)
    end

    def render(json:, status: :ok)
      raise DoubleRenderError, "render called twice in one request" if @response

      @response = Response.new(status: STATUS_CODES.fetch(status), body: json)
    end

    def head(status)
      raise DoubleRenderError, "head called twice in one request" if @response

      @response = Response.new(status: STATUS_CODES.fetch(status), body: {})
    end
  end

  # Captures the rescued exception class when prepended onto rails_example's
  # checked-in test shim (which predates this recorder).
  module DispatchRecorder
    attr_reader :last_rescued_exception_class

    def dispatch(action_name)
      @last_rescued_exception_class = nil
      action = action_name.to_sym
      return ActionController::API::Response.new(status: 404, body: { error: "unknown action" }) unless
        self.class.action_methods.include?(action)

      begin
        run_action_with_callbacks(action)
      rescue StandardError => error
        handler = self.class.rescue_handler_for(error)
        raise error unless handler

        @last_rescued_exception_class = error.class.name
        send(handler, error)
      end
      @response
    end
  end

  module InjectedCurrentUser
    private

    def current_user
      @injected_current_user
    end
  end

  def self.install_action_controller_shim!
    return if defined?(ActionController::API)

    controller_module = Module.new
    Object.const_set(:ActionController, controller_module)
    controller_module.const_set(:API, NeutralRuntime::ApiController)
  end
end
