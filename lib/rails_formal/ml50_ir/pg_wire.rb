# frozen_string_literal: true

require "socket"
require "openssl"
require "base64"
require "securerandom"
require "uri"

module RailsFormal
  module Ml50Ir
    # Minimal PostgreSQL v3 simple-query client used only by the ML50
    # differential. It supports trust, cleartext, MD5, and SCRAM-SHA-256
    # authentication, text-format DataRows, and SQLSTATE error reporting. It is
    # not a general-purpose driver: parameters are literal-quoted fixture rows,
    # there is no connection pool, COPY support, TLS, or binary format.
    class PgWire
      class ConnectionError < StandardError; end

      class QueryError < StandardError
        attr_reader :sqlstate, :severity

        def initialize(message, sqlstate: nil, severity: nil)
          @sqlstate = sqlstate
          @severity = severity
          super(message)
        end
      end

      def self.connect(dsn)
        client = new(dsn)
        client.connect
        client
      end

      def self.quote(value)
        case value
        when nil then "NULL"
        when Integer, Float then value.to_s
        when true then "TRUE"
        when false then "FALSE"
        else "'#{value.to_s.gsub("'", "''")}'"
        end
      end

      attr_reader :server_version, :sqlstate

      def initialize(dsn)
        @uri = URI.parse(dsn)
        @host = @uri.host || "127.0.0.1"
        @port = @uri.port || 5432
        @user = decode(@uri.user || "postgres")
        @password = decode(@uri.password || "")
        @database = @uri.path.to_s.delete_prefix("/")
        @database = @user if @database.empty?
        @socket = nil
        @parameters = {}
      end

      def connect
        @socket = TCPSocket.new(@host, @port)
        @socket.binmode
        startup
        self
      rescue Errno::ECONNREFUSED, Errno::EHOSTUNREACH, Errno::ETIMEDOUT => error
        raise ConnectionError, "PostgreSQL connection failed: #{error.message}"
      end

      def exec(sql)
        run_query(sql)
        true
      end

      def exec_params(sql, params)
        rewritten = sql.gsub(/\$(\d+)/) { PgWire.quote(params.fetch(Integer(Regexp.last_match(1)) - 1)) }
        run_query(rewritten)
        true
      end

      def fetch(sql)
        run_query(sql)
      end

      def close
        return unless @socket

        write_message("X", "")
      rescue StandardError
        nil
      ensure
        @socket&.close
        @socket = nil
      end

      private

      def decode(value)
        URI.decode_www_form_component(value.to_s)
      end

      def startup
        payload = [196608].pack("N")
        { "user" => @user, "database" => @database, "client_encoding" => "UTF8",
          "application_name" => "rails_formal_ml50_ir" }.each do |key, value|
          payload << key << "\0" << value.to_s << "\0"
        end
        payload << "\0"
        @socket.write([payload.bytesize + 4].pack("N") + payload)
        await_authentication
      end

      def await_authentication
        loop do
          type, payload = read_message
          case type
          when "R"
            code = payload.unpack1("N")
            case code
            when 0
              next
            when 3
              write_message("p", @password + "\0")
            when 5
              salt = payload.byteslice(4, 4)
              inner = OpenSSL::Digest::MD5.hexdigest(@password + @user)
              response = "md5" + OpenSSL::Digest::MD5.hexdigest(inner + salt)
              write_message("p", response + "\0")
            when 10
              mechanisms = payload.byteslice(4..).split("\0").reject(&:empty?)
              unless mechanisms.include?("SCRAM-SHA-256")
                raise ConnectionError, "unsupported PostgreSQL SASL mechanisms #{mechanisms.inspect}"
              end
              scram_start
            when 11
              scram_continue(payload.byteslice(4..))
            when 12
              scram_finish(payload.byteslice(4..))
            else
              raise ConnectionError, "unsupported PostgreSQL authentication code #{code}"
            end
          when "S"
            key, value = payload.split("\0")
            @parameters[key] = value
            @server_version ||= value if key == "server_version"
          when "K"
            next
          when "Z"
            return
          when "E"
            raise error_from(payload)
          when "N"
            next
          else
            raise ConnectionError, "unexpected PostgreSQL startup message #{type.inspect}"
          end
        end
      end

      def scram_start
        @scram_nonce = SecureRandom.hex(18)
        @scram_first_bare = "n=,r=#{@scram_nonce}"
        initial = "n,,#{@scram_first_bare}"
        write_message("p", "SCRAM-SHA-256\0" + [initial.bytesize].pack("N") + initial)
      end

      def scram_continue(server_first)
        attributes = parse_scram(server_first)
        unless attributes.fetch("r", "").start_with?(@scram_nonce)
          raise ConnectionError, "SCRAM server nonce does not extend the client nonce"
        end

        salt = Base64.strict_decode64(attributes.fetch("s"))
        iterations = Integer(attributes.fetch("i"))
        salted = OpenSSL::KDF.pbkdf2_hmac(@password, salt: salt, iterations: iterations, length: 32, hash: "sha256")
        client_key = OpenSSL::HMAC.digest("SHA256", salted, "Client Key")
        stored_key = OpenSSL::Digest::SHA256.digest(client_key)
        final_without_proof = "c=biws,r=#{attributes.fetch('r')}"
        auth_message = "#{@scram_first_bare},#{server_first},#{final_without_proof}"
        signature = OpenSSL::HMAC.digest("SHA256", stored_key, auth_message)
        proof = client_key.bytes.each_with_index.map { |byte, index| byte ^ signature.getbyte(index) }.pack("C*")
        @scram_server_key = OpenSSL::HMAC.digest("SHA256", salted, "Server Key")
        @scram_auth_message = auth_message
        write_message("p", "#{final_without_proof},p=#{Base64.strict_encode64(proof)}")
      end

      def scram_finish(server_final)
        attributes = parse_scram(server_final)
        return unless attributes["v"]

        expected = OpenSSL::HMAC.digest("SHA256", @scram_server_key, @scram_auth_message)
        observed = Base64.strict_decode64(attributes.fetch("v"))
        raise ConnectionError, "SCRAM server signature mismatch" unless observed == expected
      end

      def parse_scram(text)
        text.split(",").to_h do |pair|
          key, value = pair.split("=", 2)
          [key, value]
        end
      end

      def run_query(sql)
        write_message("Q", sql + "\0")
        rows = []
        column_types = []
        query_error = nil
        loop do
          type, payload = read_message
          case type
          when "T"
            column_types = parse_row_description(payload)
            next
          when "D"
            rows << parse_data_row(payload, column_types)
          when "C", "I", "N"
            next
          when "Z"
            raise query_error if query_error

            return rows
          when "E"
            # Consume the following ReadyForQuery before raising so the next
            # simple query starts on a clean protocol boundary.
            query_error = error_from(payload)
          else
            next
          end
        end
      end

      def parse_row_description(payload)
        count = payload.unpack1("n")
        offset = 2
        Array.new(count) do
          terminator = payload.index("\0", offset)
          offset = terminator + 1
          offset += 4 # table oid
          offset += 2 # attribute number
          type_oid = payload.unpack1("N", offset: offset)
          offset += 4
          offset += 2 # type size
          offset += 4 # type modifier
          offset += 2 # format code
          type_oid
        end
      end

      def parse_data_row(payload, column_types)
        count = payload.unpack1("n")
        offset = 2
        Array.new(count) do |index|
          length = payload.unpack1("l>", offset: offset)
          offset += 4
          if length.negative?
            nil
          else
            value = payload.byteslice(offset, length)
            offset += length
            normalize_value(value.force_encoding(Encoding::UTF_8), column_types[index])
          end
        end
      end

      # Text-format normalization for the fixture value domain. Type OIDs avoid
      # guessing from the text: 16 bool, 20/21/23/26 integers, 700/701/1700
      # numeric floats, everything else remains text.
      def normalize_value(value, type_oid)
        case type_oid
        when 16 then value == "t" ? 1 : 0
        when 20, 21, 23, 26 then Integer(value)
        when 700, 701, 1700 then Float(value)
        else value
        end
      end

      def error_from(payload)
        fields = {}
        offset = 0
        while offset < payload.bytesize
          code = payload.getbyte(offset)
          break if code.zero?

          offset += 1
          terminator = payload.index("\0", offset)
          fields[code.chr] = payload.byteslice(offset, terminator - offset).force_encoding(Encoding::UTF_8)
          offset = terminator + 1
        end
        QueryError.new(fields.fetch("M", "PostgreSQL error"), sqlstate: fields["C"], severity: fields["S"])
      end

      def read_message
        header = read_exact(5)
        type = header.byteslice(0, 1)
        length = header.byteslice(1, 4).unpack1("N")
        payload = length > 4 ? read_exact(length - 4) : +""
        [type, payload]
      end

      def read_exact(length)
        data = +""
        while data.bytesize < length
          chunk = @socket.read(length - data.bytesize)
          raise ConnectionError, "PostgreSQL connection closed" unless chunk

          data << chunk
        end
        data
      end

      def write_message(type, payload)
        @socket.write(type + [payload.bytesize + 4].pack("N") + payload)
      end
    end
  end
end
