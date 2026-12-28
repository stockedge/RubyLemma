# frozen_string_literal: true

require_relative "neutral_runtime_core"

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
