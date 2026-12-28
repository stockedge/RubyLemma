require_relative "gen_db_delta"

module RailsFormal
  module GenTransactionInsert
    module_function

    def fields(payload, table)
      return nil unless payload[:connection].instance_variable_get(:@raw_connection).is_a?(SQLite3::Database)

      sql = payload[:sql]
      match = /\AINSERT INTO "([A-Za-z_]\w*)" \(("[A-Za-z_]\w*"(?:, "[A-Za-z_]\w*")*)\) VALUES \((\?(?:, \?)*)\) RETURNING "id"\z/.match(sql)
      return nil unless match && match[1] == table
      columns = match[2].scan(/"([A-Za-z_]\w*)"/).flatten
      return nil unless columns.uniq.size == columns.size
      bind_count = match[3].count("?")
      binds = payload[:type_casted_binds]
      return nil unless binds.is_a?(Array) && bind_count == columns.length && binds.length == columns.length

      id = payload[:connection].instance_variable_get(:@raw_connection).last_insert_row_id
      return nil unless id.is_a?(Integer)

      columns.zip(binds).each_with_object({}) do |(column, value), result|
        next unless value.is_a?(Integer)

        result[column] = [
          GenDbDelta.digest(value),
          GenDbDelta.digest(table, column, "id", id)
        ]
      end
    rescue StandardError
      nil
    end
  end
end
