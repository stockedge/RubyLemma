# frozen_string_literal: true

require "json"
require "digest"
require "tmpdir"
require_relative "adapters"
require_relative "guarded_roundtrip"
require_relative "kotlin_runtime"
require_relative "sdk/process_runner"

module ML50
  # A trusted fixture produces four expressions evaluated in the target language.
  # Each program runs the complete corpus, with an explicit input echo per row.
  module NativeBatch
    module_function

    def decode(stdout, rows, signed_zero: false)
      raise ArgumentError, "empty corpus" if rows.empty?
      lines = stdout.lines
      raise ArgumentError, "incomplete or extra output" unless lines.length == rows.length

      lines.each_with_index.map do |line, i|
        fields = JSON.parse(line)
        unless fields.is_a?(Array) && fields.length == 7 &&
               fields.first(3).eql?([i, rows[i].fetch("unit"), rows[i].fetch("qty")])
          raise ArgumentError, "invalid native row #{i}"
        end
        fields.last(4).map do |value|
          next -0.0 if signed_zero && value == "-0"
          raise ArgumentError, "invalid native value at #{i}" unless value.is_a?(Integer)

          value
        end
      end
    rescue JSON::ParserError => e
      raise ArgumentError, "malformed native output: #{e.message}"
    end

    def program(lang, expressions, rows)
      raise ArgumentError, "expected four expressions" unless expressions.length == 4
      inputs = rows.map { |h| h.values_at("unit", "qty") }
      raise ArgumentError, "invalid inputs" if inputs.empty? || !inputs.flatten(1).all?(Integer)
      data = JSON.generate(inputs)
      tuples = inputs.map { |a, b| "{#{a},#{b}}" }.join(",")
      expr = expressions.map { |e| "(#{e})" }.join(", ")
      case lang
      when "vbscript"
        unless (expressions.all? { |source| Adapters::VBSCRIPT_FEE.match?(source) } && inputs.flatten.all? { |n| n.abs <= 32_767 }) ||
               GuardedRoundTrip.bounded_batch?(lang, expressions, rows)
          raise ArgumentError, "outside vbscript fee domain"
        end
        row_lines = inputs.each_with_index.map do |(u, q), idx|
          "rows(#{idx}, 0) = CLng(#{u}) : rows(#{idx}, 1) = CLng(#{q})"
        end.join("\n")
        ["batch.vbs", <<~VBS, [], [Adapters::CSCRIPT_BIN, "//Nologo", "batch.vbs"]]
          Option Explicit
          Function FeeIf(cond, tVal, fVal)
            If cond Then
              FeeIf = CLng(tVal)
            Else
              FeeIf = CLng(fVal)
            End If
          End Function
          Dim rows(#{rows.length - 1}, 1)
          #{row_lines}
          Dim i, unit, qty, r1, r2, r3, r4
          For i = 0 To #{rows.length - 1}
            unit = rows(i, 0)
            qty = rows(i, 1)
            r1 = CLng(#{expressions[0]})
            r2 = CLng(#{expressions[1]})
            r3 = CLng(#{expressions[2]})
            r4 = CLng(#{expressions[3]})
            WScript.StdOut.WriteLine "[" & i & "," & unit & "," & qty & "," & r1 & "," & r2 & "," & r3 & "," & r4 & "]"
          Next
        VBS
      when "assembly_language"
        unless (expressions.all? { |source| Adapters::ASM_FEE.match?(source) } && inputs.flatten.all? { |n| n.abs <= 32_767 }) ||
               GuardedRoundTrip.bounded_batch?(lang, expressions, rows)
          raise ArgumentError, "outside assembly_language fee domain"
        end
        nasm_fmt = Gem.win_platform? ? "win64" : "elf64"
        build = [
          [Adapters::NASM_BIN, "-f", nasm_fmt, "batch.asm", "-o", "batch.obj"],
          [Adapters::GCC_BIN, "batch.obj", "-o", "batch.exe"]
        ]
        fns = expressions.each_with_index.map { |source, idx| emit_x86_64_expr(source, idx) }.join("\n")
        data_lines = inputs.map { |u, q| "    dq #{u}, #{q}" }.join("\n")
        ["batch.asm", <<~ASM, build, ["./batch.exe"]]
          default rel
          extern printf
          global main

          section .rodata
          fmt db "[%lld,%lld,%lld,%lld,%lld,%lld,%lld]", 10, 0
          align 8
          rows_data:
          #{data_lines}

          section .text
          #{fns}
          main:
              push rbx
              push r12
              push r13
              push r14
              push r15
              sub rsp, 64
              xor ebx, ebx
              lea r14, [rows_data]
          .loop:
              cmp rbx, #{rows.length}
              jge .done
              mov r12, [r14]
              mov r13, [r14 + 8]
              call eval_expr_0
              mov [rsp + 32], rax
              call eval_expr_1
              mov [rsp + 40], rax
              call eval_expr_2
              mov [rsp + 48], rax
              call eval_expr_3
              mov [rsp + 56], rax
              lea rcx, [fmt]
              mov rdx, rbx
              mov r8, r12
              mov r9, r13
              call printf
              add r14, 16
              inc rbx
              jmp .loop
          .done:
              add rsp, 64
              pop r15
              pop r14
              pop r13
              pop r12
              pop rbx
              xor eax, eax
              ret
        ASM
      when "fortran"
        unless (expressions.all? { |source| Adapters::FORTRAN_FEE.match?(source) } && inputs.flatten.all? { |n| n.abs <= 32_767 }) ||
               GuardedRoundTrip.bounded_batch?(lang, expressions, rows)
          raise ArgumentError, "outside fortran fee domain"
        end
        build = [Adapters::GFORTRAN_BIN, "-std=f2018", "-O2", "batch.f90", "-o", "batch.exe"]
        row_lines = inputs.each_with_index.map do |(u, q), idx|
          "  rows(#{idx + 1}, 1) = #{u}_int32; rows(#{idx + 1}, 2) = #{q}_int32"
        end.join("\n")
        ["batch.f90", <<~FORTRAN, build, ["./batch.exe"]]
          program batch
            use, intrinsic :: iso_fortran_env, only: int32
            implicit none
            integer(int32) :: rows(#{rows.length}, 2)
            integer(int32) :: i, unit, qty, r1, r2, r3, r4
          #{row_lines}
            do i = 1, #{rows.length}
              unit = rows(i, 1)
              qty = rows(i, 2)
              r1 = #{expressions[0]}
              r2 = #{expressions[1]}
              r3 = #{expressions[2]}
              r4 = #{expressions[3]}
              write(*, '(A,I0,A,I0,A,I0,A,I0,A,I0,A,I0,A,I0,A)') '[', i - 1, ',', unit, ',', qty, ',', r1, ',', r2, ',', r3, ',', r4, ']'
            end do
          end program batch
        FORTRAN
      when "lua"
        unless (expressions.all? { |source| Adapters::LUA_FEE.match?(source) } && inputs.flatten.all? { |n| n.abs <= 32_767 }) ||
               GuardedRoundTrip.bounded_batch?(lang, expressions, rows)
          raise ArgumentError, "outside lua fee domain"
        end
        ["batch.lua", <<~LUA, [], [Adapters::LUA_BIN, "-E", "batch.lua"]]
          assert(_VERSION == "Lua 5.4" and math.maxinteger == 9223372036854775807)
          for i, row in ipairs({#{tuples}}) do
            local unit, qty = row[1], row[2]
            local values = {i - 1, unit, qty, #{expr}}
            for _, v in ipairs(values) do assert(math.type(v) == "integer") end
            print("[" .. table.concat(values, ",") .. "]")
          end
        LUA
      when "powershell"
        raise ArgumentError, "outside guarded integer domain" unless GuardedRoundTrip.bounded_batch?(lang, expressions, rows)
        argv = [ENV.fetch("PWSH_BIN", "pwsh"), "-NoProfile", "-NonInteractive", "-File", "batch.ps1"]
        ["batch.ps1", <<~POWERSHELL, [], argv]
          $ErrorActionPreference = 'Stop'
          if ($PSVersionTable.PSVersion.ToString() -ne '7.6.9') { throw 'unexpected PowerShell version' }
          $inputs = @(#{inputs.flatten.join(",")})
          for ($i = 0; $i -lt $inputs.Count; $i += 2) {
            $unit = $inputs[$i]
            $qty = $inputs[$i + 1]
            $values = @([int]($i / 2), $unit, $qty, #{expr})
            foreach ($v in $values) { if ($v -isnot [int]) { throw 'non-Int32 observation' } }
            [Console]::WriteLine('[' + ($values -join ',') + ']')
          }
        POWERSHELL
      when "kotlin", "scala"
        unless (expressions.all? { |source| Adapters::JVM_FEE.match?(source) } && inputs.flatten.all? { |n| n.abs <= 32_767 }) ||
               GuardedRoundTrip.bounded_batch?(lang, expressions, rows)
          raise ArgumentError, "outside #{lang} fee domain"
        end
        if lang == "scala"
          build, execute = ScalaRuntime.commands(Adapters::JAVA_BIN, "Batch.scala", "batch.jar")
          return ["Batch.scala", <<~SCALA, build, execute]
            object Batch {
              def main(args: Array[String]): Unit = {
                val rows = Array[Int](#{inputs.flatten.join(",")})
                for (i <- 0 until rows.length / 2) {
                  val unit = rows(i * 2)
                  val qty = rows(i * 2 + 1)
                  println(Array[Int](i, unit, qty, #{expr}).mkString("[", ",", "]"))
                }
              }
            }
          SCALA
        end
        build, execute = KotlinRuntime.commands(Adapters::JAVA_BIN, "Batch.kt", "classes")
        ["Batch.kt", <<~KT, build, execute]
          fun main() {
            val rows = intArrayOf(#{inputs.flatten.join(",")})
            for (i in 0 until rows.size / 2) {
              val unit = rows[i * 2]
              val qty = rows[i * 2 + 1]
              println(intArrayOf(i, unit, qty, #{expr}).contentToString())
            }
          }
        KT
      when "visual_basic"
        unless (expressions.all? { |source| Adapters::VB_FEE.match?(source) } && inputs.flatten.all? { |n| n.abs <= 32_767 }) ||
               GuardedRoundTrip.bounded_batch?(lang, expressions, rows)
          raise ArgumentError, "outside VB fee domain"
        end
        build = [Adapters::DOTNET_BIN, "build", "Batch.vbproj", "--nologo", "-o", "out"]
        ["Program.vb", <<~VB, build, [Adapters::DOTNET_BIN, "out/Batch.dll"]]
          Module Program
            Sub Main()
              Dim rows As Integer(,) = {#{tuples}}
              For i As Integer = 0 To rows.GetLength(0) - 1
                Dim unit As Integer = rows(i, 0)
                Dim qty As Integer = rows(i, 1)
                Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(New Integer() {i, unit, qty, #{expr}}))
              Next
            End Sub
          End Module
        VB
      when "perl"
        unless (expressions.all? { |source| Adapters::PERL_FEE.match?(source) } && inputs.flatten.all? { |n| n.abs <= 32_767 }) ||
               GuardedRoundTrip.bounded_batch?(lang, expressions, rows)
          raise ArgumentError, "outside Perl fee domain"
        end
        ["batch.pl", <<~PERL, [], [Adapters::PERL_BIN, "batch.pl"]]
          use strict;
          use warnings;
          use integer;
          use Config;
          use JSON::PP;
          die unless $Config{ivsize} == 8 && $^V =~ /^v5\\.42\\./;
          my $i = 0;
          for my $row (@{#{data}}) {
            my ($unit, $qty) = @$row;
            print encode_json([$i++, $unit, $qty, #{expr}]), "\\n";
          }
        PERL
      when "ruby"
        ["batch.rb", <<~RUBY, [], [Adapters::RUBY_BIN, "batch.rb"]]
          require "json"
          #{data}.each_with_index do |(unit,qty),i|
            puts JSON.generate([i,unit,qty,#{expr}])
          end
        RUBY
      when "python"
        ["batch.py", <<~PY, [], [Adapters::PYTHON_BIN, "-I", "batch.py"]]
          import json
          for i,(unit,qty) in enumerate(#{data}):
              print(json.dumps([i,unit,qty,#{expr}]))
        PY
      when "typescript", "javascript"
        path = lang == "typescript" ? "batch.ts" : "batch.mjs"
        annotation = lang == "typescript" ? ": number[][]" : ""
        [path, <<~JS, [], [Adapters::NODE_BIN, path]]
          const rows#{annotation} = #{data};
          rows.forEach(([unit,qty],i) => {
            const values = [#{expr}].map(n => Object.is(n, -0) ? "-0" : n);
            console.log(JSON.stringify([i,unit,qty,...values]));
          });
        JS
      when "go"
        ["batch.go", <<~GO, [], [Adapters::GO_BIN, "run", "batch.go"]]
          package main
          import ("encoding/json"; "os")
          func main() {
            enc := json.NewEncoder(os.Stdout)
            for i,p := range [][2]int64{#{tuples}} {
              unit,qty := p[0],p[1]
              if err := enc.Encode([]int64{int64(i),unit,qty,#{expr}}); err != nil { panic(err) }
            }
          }
        GO
      when "java"
        ["Batch.java", <<~JAVA, [], [Adapters::JAVA_BIN, "Batch.java"]]
          class Batch {
            public static void main(String[] args) {
              int i = 0;
              for (int[] p : new int[][]{#{tuples}}) {
                int unit = p[0], qty = p[1];
                System.out.println(java.util.Arrays.toString(new int[]{i++,unit,qty,#{expr}}));
              }
            }
          }
        JAVA
      when "csharp"
        build = [Adapters::DOTNET_BIN, "build", "Batch.csproj", "--nologo", "-o", "out"]
        ["Program.cs", <<~CS, build, [Adapters::DOTNET_BIN, "out/Batch.dll"]]
          int i = 0;
          foreach (var (unit,qty) in new (int,int)[]{#{tuples.tr("{}", "()")}}) {
            System.Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new int[]{i++,unit,qty,#{expr}}));
          }
        CS
      when "c", "cpp"
        cpp = lang == "cpp"
        path = cpp ? "batch.cpp" : "batch.c"
        build = [cpp ? Adapters::CXX_BIN : Adapters::GCC_BIN, cpp ? "-std=c++20" : "-std=c17", "-O2", path, "-o", "batch.exe"]
        [path, <<~C, build, ["./batch.exe"]]
          #include <stdio.h>
          int main(void) {
            int rows[][2] = {#{tuples}};
            for (int i = 0; i < #{rows.length}; ++i) {
              int unit=rows[i][0], qty=rows[i][1];
              printf("[%d,%d,%d,%d,%d,%d,%d]\\n",i,unit,qty,#{expr});
            }
            return 0;
          }
        C
      when "rust"
        build = [Adapters::RUSTC_BIN, "-C", "overflow-checks=yes", "batch.rs", "-o", "batch.exe"]
        ["batch.rs", <<~RS, build, ["./batch.exe"]]
          fn main() {
            let rows: [[i64;2];#{rows.length}] = #{data};
            for (i,&[unit,qty]) in rows.iter().enumerate() {
              println!("{:?}", [i as i64,unit,qty,#{expr}]);
            }
          }
        RS
      when "sql"
        ["batch.rb", <<~RUBY, [], [Adapters::RUBY_BIN, "batch.rb"]]
          require "json"
          require "sqlite3"
          db = SQLite3::Database.new(":memory:")
          stmt = db.prepare(#{"SELECT #{expr} FROM (SELECT ? AS unit, ? AS qty)".dump})
          #{data}.each_with_index do |(unit,qty),i|
            values = stmt.execute!(unit,qty).fetch(0)
            puts JSON.generate([i,unit,qty,*values])
          end
        RUBY
      else
        raise AdapterSDK::UnsupportedSyntax, "no native batch for #{lang}"
      end
    end

    def emit_x86_64_expr(source, idx)
      if (match = Adapters::ASM_FEE.match(source))
        u_jmp = match[1] == "<=" ? "jg" : "jge"
        q_jmp = match[3] == "<=" ? "jg" : "jge"
        op_ins = match[5] == "*" ? "imul rax, r13" : "add rax, r13"
        return <<~ASM
          eval_expr_#{idx}:
              cmp r12, #{match[2]}
              #{u_jmp} .zero_#{idx}
              cmp r13, #{match[4]}
              #{q_jmp} .zero_#{idx}
              mov rax, r12
              #{op_ins}
              ret
          .zero_#{idx}:
              xor eax, eax
              ret
        ASM
      end
      ir = Adapters.parse_infix_expr(source, "assembly_language")
      lines = []
      emit_x86_64_arith(ir, lines)
      "eval_expr_#{idx}:\n#{lines.join("\n")}\n    pop rax\n    ret\n"
    end

    def emit_x86_64_arith(node, lines)
      case node["kind"]
      when "var"
        lines << (node["name"] == "unit" ? "    push r12" : "    push r13")
      when "lit"
        lines << "    mov rax, #{node['value']}"
        lines << "    push rax"
      when "bin"
        emit_x86_64_arith(node["lhs"], lines)
        emit_x86_64_arith(node["rhs"], lines)
        lines << "    pop rcx"
        lines << "    pop rax"
        lines << (node["op"] == "mul" ? "    imul rax, rcx" : "    add rax, rcx")
        lines << "    push rax"
      else
        raise AdapterSDK::UnsupportedSyntax, "unsupported x86_64 node: #{node['kind']}"
      end
    end

    def run(lang, expressions, rows, timeout_ms: nil)
      implicit_timeout = timeout_ms.nil?
      timeout_factor = implicit_timeout ? AdapterSDK.local_timeout_factor : 1
      timeout_ms = 60_000 * timeout_factor if implicit_timeout
      path, text, build, execute = program(lang, expressions, rows)
      result = { "program_sha256" => Digest::SHA256.hexdigest(text), "commands" => [] }
      Dir.mktmpdir("ml50-native") do |dir|
        File.binwrite(File.join(dir, path), text)
        File.write(File.join(dir, "Batch.csproj"), Adapters::CSHARP_PROJECT) if lang == "csharp"
        runner = SDK::ProcessRunner.new(stdout_path: File.join(dir, "out.log"), stderr_path: File.join(dir, "err.log"))
        env = {}
        File.write(File.join(dir, "Batch.vbproj"), Adapters::VB_PROJECT) if lang == "visual_basic"
        if %w[csharp visual_basic].include?(lang)
          File.write(File.join(dir, "global.json"), JSON.generate(sdk: { version: "8.0.100", rollForward: "latestFeature" }))
          env.merge!(ENV.to_h.select { |k, _| %w[programfiles programfiles(x86) programdata systemdrive].include?(k.downcase) })
          env.merge!("APPDATA" => dir, "LOCALAPPDATA" => dir, "DOTNET_CLI_HOME" => dir,
                     "DOTNET_NOLOGO" => "1", "DOTNET_CLI_TELEMETRY_OPTOUT" => "1",
                     "DOTNET_ADD_GLOBAL_TOOLS_TO_PATH" => "0")
        end
        env["GEM_PATH"] = Gem.path.join(File::PATH_SEPARATOR) if lang == "sql"
        env.merge!("GOTOOLCHAIN" => "local", "GOPROXY" => "off", "GOENV" => "off") if lang == "go"
        remaining = timeout_ms
        build_steps = build.first.is_a?(Array) ? build : (build.empty? ? [] : [build])
        steps = build_steps + [execute]
        steps.each_with_index do |argv, step_idx|
          return result.merge("status" => "timeout") unless remaining.positive?
          command_timeout_ms = remaining
          proc_result = runner.run(argv, timeout_ms: command_timeout_ms, cwd: dir, extra_env: env)
          remaining -= proc_result.duration_ms.ceil
          display = case lang
                    when "kotlin" then KotlinRuntime.display(argv)
                    when "scala" then ScalaRuntime.display(argv)
                    else argv
                    end
          result["commands"] << {
            "argv" => [File.basename(display.first), *display.drop(1)],
            "exit_code" => proc_result.exit_code, "signal" => proc_result.signal,
            "timeout" => proc_result.timed_out?, "stdout_sha256" => Digest::SHA256.hexdigest(proc_result.stdout),
            "stderr_sha256" => Digest::SHA256.hexdigest(proc_result.stderr)
          }.tap do |command|
            if implicit_timeout && timeout_factor > 1
              command["timeout_ms"] = command_timeout_ms
              command["timeout_factor"] = timeout_factor
            end
          end
          return result.merge("status" => "timeout") if proc_result.timed_out?
          return result.merge("status" => "unavailable") unless proc_result.spawned?
          unless proc_result.exit_code == 0 && !proc_result.stdout_truncated && !proc_result.stderr_truncated
            detail = proc_result.stderr.empty? ? proc_result.stdout : proc_result.stderr
            return result.merge("status" => "error", "reason" => detail.byteslice(0, 600).force_encoding("UTF-8").scrub)
          end
          next unless step_idx == steps.length - 1

          begin
            values = decode(proc_result.stdout, rows, signed_zero: %w[javascript typescript].include?(lang))
            return result.merge("status" => "ok", "values" => values)
          rescue ArgumentError => e
            return result.merge("status" => "error", "reason" => e.message)
          end
        end
      end
    rescue JvmRuntime::Unavailable => e
      { "status" => "unavailable", "reason" => e.message, "commands" => [] }
    end
  end
end
