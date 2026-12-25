# frozen_string_literal: true
require "digest"
require "json"

module RailsFormal
  module GenDbDelta
    module_function

    def digest(*parts)
      Digest::SHA256.hexdigest(JSON.generate(parts))
    end

    def outbox_target?(target)
      Array === target && target.size.between?(2,3) &&
        target.all? { |s| String === s && /\A[A-Za-z_]\w{0,127}\z/.match?(s) }
    end

    def valid_outbox_rows?(rows)
      Array === rows && rows.size <= 1024 &&
        rows.all? { |id| String === id && /\A[0-9a-f]{64}\z/.match?(id) } && rows == rows.sort
    end

    def outbox_rows(connection,target,reopen:,fields:nil)
      return unless outbox_target?(target)
      raw = connection&.instance_variable_get(:@raw_connection)
      return unless defined?(SQLite3::Database) && SQLite3::Database === raw
      path = raw.filename("main")
      return unless path && File.file?(path)
      db = reopen ? SQLite3::Database.new(path,readonly:true) : raw
      table,column,body = target
      extra = body ? %Q{, t."#{body}" AS payload} : ""
      return unless db.get_first_value("SELECT type FROM main.sqlite_master WHERE name=?",[table]) == "table"
      rows = db.execute(%Q{SELECT t."#{column}" AS jid#{extra} FROM main."#{table}" AS t LIMIT 1025})
      return if rows.size > 1024
      if body
        fields["outbox_file"] = Digest::SHA256.hexdigest(File.realpath(path))
        fields["outbox_payloads"] = {}
      end
      rows.map do |row|
        id = Hash === row ? row["jid"] : row.first
        return unless String === id && id.bytesize.between?(1,256)
        key = Digest::SHA256.hexdigest(id)
        if body
          text = Hash === row ? row["payload"] : row[1]
          return unless String === text && text.bytesize.between?(1,65536)
          fields["outbox_payloads"][key] = Digest::SHA256.hexdigest(text)
        end
        key
      end.sort
    rescue StandardError
      nil
    ensure
      db.close if reopen && db
    end

    def worker_read(tp,target)
      table,id,body = target
      sql = tp.binding.local_variable_get(:sql)
      binds = tp.binding.local_variable_get(:bind_vars)
      binds = binds.first if binds.size == 1 && Array === binds.first
      return unless binds.size == 1 && String === binds.first &&
        /\A\s*SELECT\s+#{body}\s+FROM\s+main\.#{table}\s+WHERE\s+#{id}\s*=\s*\?\s*;?\s*\z/i.match?(sql)
      text = tp.return_value
      return unless String === text && text.bytesize.between?(1,65536)
      data = JSON.parse(text)
      return unless Hash === data && JSON.generate(data) == text
      {"event"=>"outbox_read","job_digest"=>Digest::SHA256.hexdigest(binds.first),
       "body_digest"=>Digest::SHA256.hexdigest(text),
       "outbox_file"=>Digest::SHA256.hexdigest(File.realpath(tp.self.filename("main")))}
    rescue StandardError
      nil
    end

    def snapshot_mapping(mapping)
      raise ArgumentError,"invalid snapshot targets" unless Hash === mapping && mapping.size.between?(1,64) &&
        mapping.values.all? { |v| valid?(v) && v[1,3].all? { |s| s.bytesize <= 128 } && v.last.bit_length <= 63 }
      mapping.sort.map(&:last)
    end

    # A single statement gives all selected cells the same SQLite read view.
    # Never create a connection, begin a transaction or materialize model objects.
    def snapshot(connection,targets)
      return unless Array === targets && targets.size.between?(1,64) && targets.all? { |v| valid?(v) }
      raw = connection&.instance_variable_get(:@raw_connection)
      return unless defined?(SQLite3::Database) && SQLite3::Database === raw
      queries = targets.each_with_index.map do |(_,table,column,key,_),i|
        %Q{SELECT #{i} AS pos, COUNT(*) AS cnt, MIN(t."#{column}") AS val FROM "#{table}" AS t WHERE t."#{key}" = ?}
      end
      rows = raw.execute(queries.join(" UNION ALL "),targets.map(&:last))
      return unless rows.size == targets.size
      values = rows.each_with_index.map do |row,i|
        row = row.values_at("pos","cnt","val") if Hash === row
        return unless row[0] == i && row[1] == 1 && Integer === row[2]
        row[2]
      end
      digest(targets,values)
    rescue StandardError
      nil
    end

    def enabled?(spec)

      Hash === spec && Hash === spec["db_operations"] &&
        spec["db_operations"].values.any? { |v| Array === v && v.size == 5 }
    end

    def valid?(v)
      Array === v && v.size == 5 && v.first == "UPDATE" && Integer === v.last &&
        v[1,3].all? { |s| String === s && /\A[A-Za-z_]\w*\z/.match?(s) }
    end

    # Only accept a single assignment and one equality constraint. Never call
    # a lazy bind converter or persist SQL and raw bind values.
    def extract(sql,binds)
      return unless sql.bytesize <= 2048 && (binds.nil? || Array === binds)
      tokens = sql.scan(/"[\w]+"|[A-Za-z_]\w*|\d+|[-+?=.,();]|\S/)
      take = -> { tokens.shift&.delete_prefix('"')&.delete_suffix('"') }
      args = (binds || []).dup
      number = lambda do
        token = tokens.shift
        if token == "?"
          args.shift
        elsif token && /\A\d{1,19}\z/.match?(token)
          token.to_i
        end
      end
      return unless tokens.shift&.casecmp?("UPDATE")
      table = take.call
      return unless tokens.shift&.casecmp?("SET")
      col = take.call
      return unless tokens.shift == "="
      paren = tokens.first == "("
      tokens.shift if paren
      coalesce = tokens.first&.casecmp?("COALESCE")
      return if coalesce && tokens.shift(2).last != "("
      return if tokens[1] == "." && (take.call != table || tokens.shift != ".")
      return unless take.call == col
      return if coalesce && tokens.shift(3) != [",","0",")"]
      op = tokens.shift
      return unless %w[+ -].include?(op)
      n = number.call
      return if paren && tokens.shift != ")"
      return unless tokens.shift&.casecmp?("WHERE")
      return if tokens[1] == "." && (take.call != table || tokens.shift != ".")
      key = take.call
      return unless tokens.shift == "="
      id = number.call
      return unless args.empty? && (tokens.empty? || tokens == [";"]) && Integer === n &&
        valid?(["UPDATE",table,col,key,id])
      {"row_digest"=>digest(table,col,key,id),"delta_digest"=>digest(op == "-" ? -n : n)}
    end
  end
end
