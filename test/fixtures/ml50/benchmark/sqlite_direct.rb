# frozen_string_literal: true

require "digest"
require "fiddle/import"
require "json"

module Native
  extend Fiddle::Importer
  LIB = Fiddle.dlopen(File.realpath(ARGV.fetch(0)))
  dlload LIB, "kernel32.dll"
  extern "unsigned long GetModuleFileNameW(void*, void*, unsigned long)"
  extern "int sqlite3_initialize(void)"
  extern "int sqlite3_open(char*, void*)"
  extern "int sqlite3_prepare_v2(void*, char*, int, void*, void*)"
  extern "int sqlite3_bind_int64(void*, int, long long)"
  extern "int sqlite3_step(void*)"
  extern "int sqlite3_column_type(void*, int)"
  extern "long long sqlite3_column_int64(void*, int)"
  extern "char* sqlite3_errmsg(void*)"
  extern "int sqlite3_finalize(void*)"
  extern "int sqlite3_close(void*)"

  def self.observe(db, sql, value)
    slot = Fiddle::Pointer.malloc(Fiddle::SIZEOF_VOIDP, Fiddle::RUBY_FREE)
    raise "prepare" unless sqlite3_prepare_v2(db, sql, -1, slot, nil).zero?
    stmt = slot.ptr
    raise "bind" unless sqlite3_bind_int64(stmt, 1, value).zero?
    code = sqlite3_step(stmt)
    return { error: sqlite3_errmsg(db).to_s, code: code } unless code == 100

    raise "expected integer" unless sqlite3_column_type(stmt, 0) == 1
    number = sqlite3_column_int64(stmt, 0)
    raise "expected one row" unless sqlite3_step(stmt) == 101
    { integer: number }
  ensure
    sqlite3_finalize(stmt) if stmt
  end
end

buffer = "\0" * 65_536
size = Native.GetModuleFileNameW(Native::LIB.to_i, buffer, 32_768)
raise "module path" unless size.between?(1, 32_767)
path = buffer.byteslice(0, size * 2).force_encoding("UTF-16LE").encode("UTF-8")
raise "unexpected DLL" unless File.identical?(path, ARGV.first)
request = JSON.parse($stdin.read)
raise "initialize" unless Native.sqlite3_initialize.zero?
slot = Fiddle::Pointer.malloc(Fiddle::SIZEOF_VOIDP, Fiddle::RUBY_FREE)
raise "open" unless Native.sqlite3_open(":memory:", slot).zero?
db = slot.ptr
begin
  results = request.fetch("inputs").map { |v| Native.observe(db, request.fetch("sql"), v) }
ensure
  raise "close" unless Native.sqlite3_close(db).zero?
end
puts JSON.generate(runtime: RUBY_DESCRIPTION, loaded_sha256: Digest::SHA256.file(path).hexdigest, results: results)
