# frozen_string_literal: true

require "sqlite3"
require "socket"
require "net/http"
require "tmpdir"
require "json"

module ML50
  module Effects
    MODEL = "test/fixtures/ml50/effects/delivery.qnt"
    CASES = { "buggy" => [false, 1, "partial"], "outage" => [true, 2, "http_failed"] }.freeze
    FIELDS = %w[atomic durable fault http pending phase queued].freeze

    class ReplayError < ArgumentError; end

    # A local service gives a real HTTP response, with no proxy or remote I/O.
    def self.deliver(id, fail_request)
      server = TCPServer.new("127.0.0.1", 0)
      worker = Thread.new do
        peer = server.accept
        request = peer.gets
        raise ReplayError, "wrong delivery identifier" unless request == "GET /deliver/#{id} HTTP/1.1\r\n"
        while (line = peer.gets)
          break if line == "\r\n"
        end
        code = fail_request ? "503 Service Unavailable" : "200 OK"
        peer.write("HTTP/1.1 #{code}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
      ensure
        peer&.close
      end
      client = Net::HTTP.new("127.0.0.1", server.addr[1], nil)
      client.open_timeout = client.read_timeout = 3
      client.max_retries = 0
      response = client.get("/deliver/#{id}")
      worker.value
      response
    ensure
      server&.close
      worker&.kill&.join
    end

    def self.run(atomic:, fault:, clock: -> { 97 })
      unless [true, false].include?(atomic) && fault.is_a?(Integer) && fault.between?(0, 3)
        raise ReplayError, "invalid effect input"
      end
      Dir.mktmpdir("ml50-effects") do |dir|
        path = File.join(dir, "delivery.sqlite3")
        db = SQLite3::Database.new(path)
        db.execute("CREATE TABLE deliveries (id INTEGER PRIMARY KEY)")
        observer = SQLite3::Database.new(path, readonly: true)
        queue = Queue.new
        trace = []
        http = 0
        record = lambda do |phase|
          durable = observer.get_first_value("SELECT COUNT(*) FROM deliveries")
          visible = db.get_first_value("SELECT COUNT(*) FROM deliveries")
          trace << { "phase" => phase, "durable" => durable, "pending" => visible - durable,
                     "http" => http, "queued" => queue.size, "atomic" => atomic, "fault" => fault }
        end
        record.call("start")
        id = clock.call
        raise ReplayError, "invalid clock tick" unless id.is_a?(Integer) && id.between?(0, 2**62)
        record.call("clock")
        db.execute("BEGIN IMMEDIATE") if atomic
        raise ReplayError, "nonempty initial state" unless db.get_first_value("SELECT COUNT(*) FROM deliveries") == 0
        record.call("read")
        db.execute("INSERT INTO deliveries VALUES (?)", [id])
        record.call("first")
        begin
          db.execute("INSERT INTO deliveries VALUES (?)", [fault == 1 ? id : id + 1])
        rescue SQLite3::ConstraintException
          db.execute("ROLLBACK") if db.transaction_active?
          record.call(atomic ? "rollback" : "partial")
          return trace
        end
        db.execute("COMMIT") if atomic
        record.call("commit")
        response = deliver(id, fault == 2)
        http = Integer(response.code)
        begin
          response.value
        rescue Net::HTTPFatalError
          raise unless http == 503
          record.call("http_failed")
          return trace
        end
        record.call("sent")
        queue.close if fault == 3
        begin
          queue.push(id)
          record.call("queued")
        rescue ClosedQueueError
          record.call("queue_failed")
        end
        trace
      ensure
        observer&.close
        db&.close
      end
    end

    def self.decode(doc, scenario)
      atomic, fault, terminal = CASES.fetch(scenario)
      unless doc.is_a?(Hash) && doc.dig("#meta", "format") == "ITF" &&
             doc.dig("#meta", "source") == MODEL && doc.dig("#meta", "status") == "violation" &&
             doc["vars"] == ["s"] && doc["states"].is_a?(Array) && doc["states"].size.between?(2, 8)
        raise ReplayError, "invalid Quint counterexample"
      end
      states = doc["states"].each_with_index.map do |item, i|
        s = item.fetch("s")
        unless item.dig("#meta", "index").eql?(i) && s.keys.sort == FIELDS && s["atomic"] == atomic
          raise ReplayError, "invalid trace step #{i}"
        end
        decoded = s.dup
        %w[durable fault http pending queued].each do |name|
          field = s.fetch(name)
          unless field.is_a?(Hash) && field.keys == ["#bigint"] && field["#bigint"].is_a?(String) &&
                 field["#bigint"].match?(/\A(?:0|[1-9]\d{0,2})\z/)
            raise ReplayError, "invalid ITF integer"
          end
          decoded[name] = Integer(field["#bigint"], 10)
        end
        raise ReplayError, "changed fault" unless decoded["fault"] == fault
        decoded
      end
      raise ReplayError, "wrong terminal effect" unless states.last["phase"] == terminal
      states
    rescue KeyError, TypeError, NoMethodError
      raise ReplayError, "malformed counterexample"
    end

    def self.replay(doc, scenario)
      expected = decode(doc, scenario)
      first = expected.first
      actual = run(atomic: first.fetch("atomic"), fault: first.fetch("fault"))
      raise ReplayError, "counterexample differs from observed runtime" unless actual == expected
      actual
    end
  end
end
