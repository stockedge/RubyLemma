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
