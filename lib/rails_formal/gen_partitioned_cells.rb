# frozen_string_literal: true

module RailsFormal
  # All files belong to the temporary replay directory. Only numeric partition
  # indices enter SQL identifiers, never names from the application.
  class GenPartitionedCells
    def initialize(path,routes)
      raise ArgumentError,"invalid routes" unless routes.all? { |n| Integer === n && n.between?(0,8) } &&
        routes.uniq.sort == (0...routes.uniq.size).to_a && routes.uniq.size >= 2
      @routes = routes
      @paths = routes.uniq.size.times.map { |i| i.zero? ? path : "#{path}.part#{i}" }
    end

    def table(id)
      "#{schema(@routes.fetch(id))}.cells"
    end

    def attach(conn)
      @paths.each_with_index do |path,i|
        name = schema(i)
        conn.execute("ATTACH DATABASE ? AS #{name}",[path]) unless i.zero?
        raise "rollback journal required" unless conn.get_first_value("PRAGMA #{name}.journal_mode") == "delete"
        conn.execute("PRAGMA #{name}.synchronous=FULL")
      end
    end

    def split(conn)
      attach(conn)
      conn.transaction(:immediate) do
        (1...@paths.length).each do |i|
          conn.execute("CREATE TABLE #{schema(i)}.cells(id INTEGER PRIMARY KEY,v INTEGER NOT NULL CHECK(typeof(v)='integer'))")
        end
        @routes.each_with_index do |part,id|
          next if part.zero?
          conn.execute("INSERT INTO #{table(id)} SELECT * FROM main.cells WHERE id=?",[id])
          raise "missing cell" unless conn.changes == 1
          conn.execute("DELETE FROM main.cells WHERE id=?",[id])
        end
      end
    end

    def read(keys)
      raise "wrong cell count" unless keys.size == @routes.size
      @paths.each_with_index.map do |path,i|
        SQLite3::Database.open(path) do |reader|
          rows = reader.execute("SELECT id,v FROM cells ORDER BY id")
          raise "wrong partition" unless rows.map(&:first) == @routes.each_index.select { |id| @routes[id] == i }
          rows.to_h { |id,v| [keys.fetch(id),v] }
        end
      end
    end

    private

    def schema(i)
      i.zero? ? "main" : "part#{i}"
    end
  end
end
