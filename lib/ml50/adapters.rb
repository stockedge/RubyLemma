# frozen_string_literal: true

require "json"
require "tmpdir"
require "prism"
require_relative "adapter_sdk"
require_relative "registry"

module ML50
  module Adapters
    PYTHON_BIN = ENV.fetch("PYTHON_BIN") do
      root = ENV.fetch("PYENV_ROOT", File.join(Dir.home, ".pyenv"))
      Dir.glob(File.join(root.tr("\\", "/"), "versions/3.12.*/python.exe")).max_by do |path|
        File.basename(File.dirname(path)).split(".").map(&:to_i)
      end || "python3"
    end
    RUBY_BIN = RbConfig.ruby
    PERL_BIN = ENV.fetch("PERL_BIN", "perl")
    NODE_BIN = ENV.fetch("NODE_BIN", "node")
    GCC_BIN = ENV.fetch("GCC_BIN", "gcc")
    CXX_BIN = ENV.fetch("CXX_BIN", "g++")
    DOTNET_BIN = ENV.fetch("DOTNET_BIN", "dotnet")
    RUSTC_BIN = ENV.fetch("RUSTC_BIN", "rustc")
    JAVAC_BIN = ENV.fetch("JAVAC_BIN", "javac")
    JAVA_BIN = ENV.fetch("JAVA_BIN", "java")
    GO_BIN = ENV.fetch("GO_BIN", "go")
    GFORTRAN_BIN = ENV.fetch("GFORTRAN_BIN", "gfortran")
    CSCRIPT_BIN = ENV.fetch("CSCRIPT_BIN", "cscript")
    NASM_BIN = ENV.fetch("NASM_BIN", "nasm")
    LUA_BIN = ENV.fetch("LUA_BIN") do
      cached = File.expand_path(Gem.win_platform? ? "../../.lake/lua143/lua-5.4.8/src/lua.exe" : "../../.lake/lua143/lua-5.4.8/src/lua", __dir__)
      File.file?(cached) ? cached : "lua"
    end

    LANGUAGE_PROFILES = AdapterSDK::LANGUAGE_PROFILES

    ROUND_TRIP_LANGUAGES = %w[ruby python typescript javascript c cpp go rust java csharp sql perl visual_basic kotlin scala fortran lua vbscript assembly_language].freeze

    JVM_FEE = /\A\(if \(\(unit (<=?) (0|[1-9][0-9]{0,3})\) && \(qty (<=?) (0|[1-9][0-9]{0,3})\)\) \(unit ([*+]) qty\) else 0\)\z/

    FEE_TYPES = { "unit" => "int", "qty" => "int" }.freeze
    VB_FEE = /\AIf\(\(\(unit (<=?) (0|[1-9][0-9]{0,3})\) AndAlso \(qty (<=?) (0|[1-9][0-9]{0,3})\)\), \(unit ([*+]) qty\), 0\)\z/
    FORTRAN_FEE = /\Amerge\(\(unit ([*+]) qty\), 0, \(\(unit (<=?) (0|[1-9][0-9]{0,3})\) \.and\. \(qty (<=?) (0|[1-9][0-9]{0,3})\)\)\)\z/
    LUA_FEE = /\A\(\(\(\(unit (<=?) (0|[1-9][0-9]{0,3})\) and \(qty (<=?) (0|[1-9][0-9]{0,3})\)\) and \(unit ([*+]) qty\)\) or 0\)\z/
    VBSCRIPT_FEE = /\AFeeIf\(\(\(unit (<=?) (0|[1-9][0-9]{0,3})\) And \(qty (<=?) (0|[1-9][0-9]{0,3})\)\), \(unit ([*+]) qty\), 0\)\z/
    ASM_FEE = /\A\(\(\(unit (<=?) (0|[1-9][0-9]{0,3})\) && \(qty (<=?) (0|[1-9][0-9]{0,3})\)\) \? \(unit ([*+]) qty\) : 0\)\z/

    # Perl 5.42 with use integer. Only comparisons supply boolean operands.
    # Reject octal literals, barewords, implicit coercions and side effects.
    PERL_FEE = /\A\(\(\(\$unit <=? (?:0|[1-9][0-9]{0,3})\) && \(\$qty <=? (?:0|[1-9][0-9]{0,3})\)\) \? \(\$unit [*+] \$qty\) : 0\)\z/
    PERL_TYPES = { "unit" => "int", "qty" => "int" }.freeze

    module_function

    def profile_for(language_id)
      LANGUAGE_PROFILES.fetch(language_id.to_s) do
        raise AdapterSDK::UnsupportedSyntax, "no semantic profile for #{language_id}"
      end
    end

    def parse_to_ir(language_id, source, types: {})
      lang = language_id.to_s
      prof_id = profile_for(lang)
      lines = source.lines.length
      span = { "start_line" => 1, "end_line" => [lines, 1].max }

      ir = case lang
           when "fortran"
             match = FORTRAN_FEE.match(source)
             unless match && types == FEE_TYPES
               raise AdapterSDK::UnsupportedSyntax, "expected typed fortran integer fee expression"
             end
             parse_infix_expr("(unit #{match[2]} #{match[3]} && qty #{match[4]} #{match[5]}) ? unit #{match[1]} qty : 0", lang)
           when "lua"
             match = LUA_FEE.match(source)
             unless match && types == FEE_TYPES
               raise AdapterSDK::UnsupportedSyntax, "expected typed lua integer fee expression"
             end
             parse_infix_expr("(unit #{match[1]} #{match[2]} && qty #{match[3]} #{match[4]}) ? unit #{match[5]} qty : 0", lang)
           when "vbscript", "assembly_language"
             pattern = lang == "vbscript" ? VBSCRIPT_FEE : ASM_FEE
             match = pattern.match(source)
             unless match && types == FEE_TYPES
               raise AdapterSDK::UnsupportedSyntax, "expected typed #{lang} integer fee expression"
             end
             parse_infix_expr("(unit #{match[1]} #{match[2]} && qty #{match[3]} #{match[4]}) ? unit #{match[5]} qty : 0", lang)
           when "visual_basic", "kotlin", "scala"
             match = (%w[kotlin scala].include?(lang) ? JVM_FEE : VB_FEE).match(source)
             unless match && types == FEE_TYPES
               raise AdapterSDK::UnsupportedSyntax, "expected typed #{lang} integer fee expression"
             end
             parse_infix_expr("(unit #{match[1]} #{match[2]} && qty #{match[3]} #{match[4]}) ? unit #{match[5]} qty : 0", lang)
           when "perl"
             unless types == PERL_TYPES && PERL_FEE.match?(source)
               raise AdapterSDK::UnsupportedSyntax, "expected a typed Perl integer fee expression"
             end
             parse_infix_expr(source.delete("$"), lang)
           when "ruby"
             parse_ruby_ast(source)
           when "python"
             parse_python_ast(source)
           when "typescript", "javascript", "go", "c", "cpp", "rust", "java", "csharp"
             parse_infix_expr(source.strip, lang)
           when "sql"
             normalized = source.strip.gsub(/\bCASE\s+WHEN\b/i, "(").gsub(/\bTHEN\b/i, ") ? (").gsub(/\bELSE\b/i, ") : (").gsub(/\bEND\b/i, ")")
             normalized = normalized.gsub(/\bAND\b/i, "&&").gsub(/\bOR\b/i, "||")
             parse_infix_expr(normalized, lang)
           else
             raise AdapterSDK::UnsupportedSyntax, "no parser for #{lang}"
           end

      inferred_syms = collect_vars(ir).each_with_object({}) { |v, h| h[v] = { "resolved" => true, "scope" => "param" } }
      AdapterSDK.build_ir_packet(
        language: lang,
        profile_id: prof_id,
        source_span: span,
        types: types,
        symbol_resolution: inferred_syms,
        ir: ir
      )
    end

    def emit_from_ir(language_id, packet)
      lang = language_id.to_s
      unless ROUND_TRIP_LANGUAGES.include?(lang)
        raise AdapterSDK::UnsupportedSyntax, "#{lang} is unidirectional-only; ir_to_source emission is unsupported"
      end
      AdapterSDK.validate_ir_packet!(packet, expected_profile_id: profile_for(lang))

      emitted = emit_expr(packet.fetch("ir"), lang)
      if lang == "fortran" && !(packet["types"] == FEE_TYPES && FORTRAN_FEE.match?(emitted))
        raise AdapterSDK::UnsupportedSyntax, "outside Fortran integer fee subset"
      end
      if lang == "lua" && !(packet["types"] == FEE_TYPES && LUA_FEE.match?(emitted))
        raise AdapterSDK::UnsupportedSyntax, "outside Lua integer fee subset"
      end
      if lang == "vbscript" && !(packet["types"] == FEE_TYPES && VBSCRIPT_FEE.match?(emitted))
        raise AdapterSDK::UnsupportedSyntax, "outside VBScript integer fee subset"
      end
      if lang == "assembly_language" && !(packet["types"] == FEE_TYPES && ASM_FEE.match?(emitted))
        raise AdapterSDK::UnsupportedSyntax, "outside Assembly integer fee subset"
      end
      if %w[kotlin scala].include?(lang) && !(packet["types"] == FEE_TYPES && JVM_FEE.match?(emitted))
        raise AdapterSDK::UnsupportedSyntax, "outside JVM Int fee subset"
      end
      if lang == "visual_basic" && !(packet["types"] == FEE_TYPES && VB_FEE.match?(emitted))
        raise AdapterSDK::UnsupportedSyntax, "outside VB Integer fee subset"
      end
      if lang == "perl" && !(packet["types"] == PERL_TYPES && PERL_FEE.match?(emitted))
        raise AdapterSDK::UnsupportedSyntax, "outside Perl integer fee subset"
      end
      emitted
    end

    def execute_native(language_id, expr_source, env, types: {})
      lang = language_id.to_s
      case lang
      when "visual_basic", "kotlin", "scala", "fortran", "lua", "vbscript", "assembly_language"
        require_relative "native_batch"
        parse_to_ir(lang, expr_source, types: types)
        unless env.keys.sort == FEE_TYPES.keys.sort && env.values.all? { |n| n.is_a?(Integer) && n.abs <= 32_767 }
          raise AdapterSDK::UnsupportedSyntax, "expected bounded #{lang} integer inputs"
        end
        batch = NativeBatch.run(lang, [expr_source] * 4, [env])
        return batch unless batch["status"] == "ok"
        { "status" => "ok", "value" => batch.fetch("values").fetch(0).fetch(0) }
      when "perl"
        parse_to_ir(lang, expr_source, types: types)
        unless env.keys.sort == PERL_TYPES.keys.sort && env.values.all? { |v| v.is_a?(Integer) && v.abs <= 32_767 }
          raise AdapterSDK::UnsupportedSyntax, "expected bounded Perl integer inputs"
        end
        code = "use integer; use Config; die unless $Config{ivsize} == 8 && $^V =~ /^v5\\.42\\./; my ($unit, $qty) = @ARGV; " \
               "print encode_json({status => 'ok', value => (#{expr_source})});"
        parse_native_json(AdapterSDK.run_sandboxed([PERL_BIN, "-MJSON::PP", "-e", code, "--", *env.values_at("unit", "qty").map(&:to_s)]))
      when "ruby"
        run_ruby_native(expr_source, env)
      when "python"
        run_python_native(expr_source, env)
      when "typescript", "javascript"
        run_node_native(expr_source, env, typescript: lang == "typescript")
      when "c", "cpp"
        run_c_native(expr_source, env, types, cpp: lang == "cpp")
      when "rust"
        run_rust_native(expr_source, env, types)
      when "java"
        run_java_native(expr_source, env, types)
      when "csharp"
        run_csharp_native(expr_source, env, types)
      when "sql"
        run_sql_native(expr_source, env)
      when "go"
        run_go_native(expr_source, env, types)
      when "powershell"
        run_powershell_native(expr_source, env)
      else
        { "status" => "unavailable", "exit_code" => nil, "stderr" => "native runtime adapter not installed for #{lang}" }
      end
    end

    # --- Parsers ---

    def parse_ruby_ast(source)
      res = Prism.parse(source)
      raise AdapterSDK::UnsupportedSyntax, "Ruby syntax error: #{res.errors.map(&:message).join('; ')}" unless res.errors.empty?
      stmts = res.value.statements.body
      raise AdapterSDK::UnsupportedSyntax, "expected single Ruby expression" unless stmts.length == 1
      prism_to_ir(stmts.first)
    end

    def prism_to_ir(node)
      case node
      when Prism::IntegerNode then { "kind" => "lit", "value" => node.value }
      when Prism::TrueNode then { "kind" => "lit", "value" => true }
      when Prism::FalseNode then { "kind" => "lit", "value" => false }
      when Prism::NilNode then { "kind" => "lit", "value" => nil }
      when Prism::StringNode then { "kind" => "lit", "value" => node.unescaped }
      when Prism::LocalVariableReadNode then { "kind" => "var", "name" => node.name.to_s }
      when Prism::ParenthesesNode
        body = node.body&.body
        raise AdapterSDK::UnsupportedSyntax, "empty parens" unless body&.length == 1
        prism_to_ir(body.first)
      when Prism::AndNode
        { "kind" => "bin", "op" => "and", "lhs" => prism_to_ir(node.left), "rhs" => prism_to_ir(node.right) }
      when Prism::OrNode
        { "kind" => "bin", "op" => "or", "lhs" => prism_to_ir(node.left), "rhs" => prism_to_ir(node.right) }
      when Prism::IfNode
        raise AdapterSDK::UnsupportedSyntax, "if requires else branch" unless node.subsequent
        thn = node.statements&.body
        els = node.subsequent.statements&.body
        raise AdapterSDK::UnsupportedSyntax, "multi-statement branch unsupported" unless thn&.length == 1 && els&.length == 1
        { "kind" => "ite", "cond" => prism_to_ir(node.predicate), "then" => prism_to_ir(thn.first), "else" => prism_to_ir(els.first) }
      when Prism::CallNode
        name = node.name.to_s
        if node.receiver.nil? && (node.arguments.nil? || node.arguments.arguments.empty?) && name.match?(/\A[a-z_][a-zA-Z0-9_]*\z/)
          return { "kind" => "var", "name" => name }
        end
        if name == "-@" && node.receiver
          return { "kind" => "neg", "expr" => prism_to_ir(node.receiver) }
        elsif name == "!" && node.receiver
          return { "kind" => "not", "expr" => prism_to_ir(node.receiver) }
        end
        op_map = { "+" => "add", "-" => "sub", "*" => "mul", "/" => "div", "%" => "mod", "==" => "eq", "<" => "lt", "<=" => "le" }
        op = op_map[name]
        raise AdapterSDK::UnsupportedSyntax, "unsupported Ruby call: #{name}" unless op && node.receiver && node.arguments&.arguments&.length == 1
        { "kind" => "bin", "op" => op, "lhs" => prism_to_ir(node.receiver), "rhs" => prism_to_ir(node.arguments.arguments.first) }
      else
        raise AdapterSDK::UnsupportedSyntax, "unsupported Ruby AST node: #{node.class.name}"
      end
    end

    def parse_python_ast(source)
      py_script = <<~'PY'
        import ast, json, sys
        src = sys.stdin.read()
        tree = ast.parse(src, mode="eval")
        def conv(n):
            if isinstance(n, ast.Constant):
                if n.value is None or isinstance(n.value, (int, bool, str)):
                    return {"kind": "lit", "value": n.value}
                raise ValueError(f"unsupported constant: {type(n.value)}")
            if isinstance(n, ast.Name):
                return {"kind": "var", "name": n.id}
            if isinstance(n, ast.UnaryOp):
                if isinstance(n.op, ast.USub):
                    return {"kind": "neg", "expr": conv(n.operand)}
                if isinstance(n.op, ast.Not):
                    return {"kind": "not", "expr": conv(n.operand)}
                raise ValueError(f"unsupported unary op: {type(n.op)}")
            if isinstance(n, ast.BoolOp):
                op = "and" if isinstance(n.op, ast.And) else "or"
                cur = conv(n.values[0])
                for v in n.values[1:]:
                    cur = {"kind": "bin", "op": op, "lhs": cur, "rhs": conv(v)}
                return cur
            if isinstance(n, ast.BinOp):
                m = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul", ast.FloorDiv: "div", ast.Mod: "mod"}
                if type(n.op) not in m:
                    raise ValueError(f"unsupported binop: {type(n.op)}")
                return {"kind": "bin", "op": m[type(n.op)], "lhs": conv(n.left), "rhs": conv(n.right)}
            if isinstance(n, ast.Compare):
                if len(n.ops) != 1 or len(n.comparators) != 1:
                    raise ValueError("chained compare unsupported")
                m = {ast.Eq: "eq", ast.Lt: "lt", ast.LtE: "le"}
                if type(n.ops[0]) not in m:
                    raise ValueError(f"unsupported cmp: {type(n.ops[0])}")
                return {"kind": "bin", "op": m[type(n.ops[0])], "lhs": conv(n.left), "rhs": conv(n.comparators[0])}
            if isinstance(n, ast.IfExp):
                return {"kind": "ite", "cond": conv(n.test), "then": conv(n.body), "else": conv(n.orelse)}
            raise ValueError(f"unsupported AST node: {type(n).__name__}")
        print(json.dumps(conv(tree.body)))
      PY
      res = AdapterSDK.run_sandboxed([PYTHON_BIN, "-X", "utf8", "-c", py_script], stdin_data: source)
      raise AdapterSDK::UnsupportedSyntax, "Python parse failed: #{res['stderr']}" unless res["status"] == "ok"
      JSON.parse(res["stdout"])
    end

    # Strict recursive-descent parser for C-family/Go/TS/SQL expression subsets
    def parse_infix_expr(source, lang)
      if lang == "go" && source.match?(/[\r\n]/)
        raise AdapterSDK::UnsupportedSyntax, "multiline Go expressions require semicolon insertion"
      end
      tokens = tokenize(source, lang)
      raise AdapterSDK::UnsupportedSyntax, "Go has no ternary operator" if lang == "go" && tokens.include?("?")
      raise AdapterSDK::UnsupportedSyntax, "empty expression" if tokens.empty?
      node, rest = parse_ternary(tokens)
      raise AdapterSDK::UnsupportedSyntax, "unexpected trailing tokens: #{rest.inspect}" unless rest.empty?
      node
    end

    def tokenize(src, lang = nil)
      ecma = %w[typescript javascript].include?(lang)
      tokens = []
      i = 0
      while i < src.length
        c = src[i]
        if c =~ /\s/
          i += 1
        elsif ecma && src[i, 3] == "==="
          tokens << "=="
          i += 3
        elsif ecma && %w[== -- ++].include?(src[i, 2])
          raise AdapterSDK::UnsupportedSyntax, "coercive equality and updates are outside the ECMAScript subset"
        elsif lang == "go" && c == ";"
          tokens << ";"
          i += 1
        elsif src[i, 2] == "&&" || src[i, 2] == "||" || src[i, 2] == "==" || src[i, 2] == "<="
          tokens << src[i, 2]
          i += 2
        elsif %w[+ - * / % < ( ) { } ? : !].include?(c)
          tokens << c
          i += 1
        elsif c == '"' && ecma
          literal = src[i..].match(/\A"(?:[^"\\\x00-\x1f]|\\(?:["\\\/bfnrt]|u[0-9a-fA-F]{4}))*"/)
          raise AdapterSDK::UnsupportedSyntax, "expected JSON-compatible ECMAScript string" unless literal
          begin
            tokens << [:str, JSON.parse(literal[0])]
          rescue JSON::ParserError
            raise AdapterSDK::UnsupportedSyntax, "invalid ECMAScript string escape"
          end
          i += literal[0].length
        elsif c == '"'
          j = i + 1
          j += 1 while j < src.length && src[j] != '"'
          raise AdapterSDK::UnsupportedSyntax, "unterminated string" if j >= src.length
          tokens << [:str, src[(i + 1)...j]]
          i = j + 1
        elsif c =~ /[0-9]/
          m = src[i..].match(/\A\d+/)
          if ecma && m[0].length > 1 && m[0].start_with?("0")
            raise AdapterSDK::UnsupportedSyntax, "legacy leading-zero literal"
          end
          tokens << [:int, m[0].to_i]
          i += m[0].length
        elsif c =~ /[a-zA-Z_]/
          m = src[i..].match(/\A[a-zA-Z_][a-zA-Z0-9_]*/)
          word = m[0]
          if ecma && %w[and or].include?(word)
            tokens << [:var, word]
            i += word.length
            next
          end
          if lang == "go" && %w[func return if else].include?(word)
            tokens << :"go_#{word}"
            i += word.length
            next
          end
          tokens << case word
                    when "true" then [:bool, true]
                    when "false" then [:bool, false]
                    when "and" then "&&"
                    when "or" then "||"
                    when "if" then :if
                    when "else" then :else
                    else [:var, word]
                    end
          i += word.length
        else
          raise AdapterSDK::UnsupportedSyntax, "unsupported character: #{c.inspect}"
        end
      end
      tokens
    end

    def parse_ternary(tokens)
      cond, rest = parse_or(tokens)
      if rest.first == "?"
        thn, rest2 = parse_ternary(rest[1..])
        raise AdapterSDK::UnsupportedSyntax, "expected ':' in ternary" unless rest2.first == ":"
        els, rest3 = parse_ternary(rest2[1..])
        return [{ "kind" => "ite", "cond" => cond, "then" => thn, "else" => els }, rest3]
      end
      [cond, rest]
    end

    def parse_or(tokens)
      lhs, rest = parse_and(tokens)
      while rest.first == "||"
        rhs, rest = parse_and(rest[1..])
        lhs = { "kind" => "bin", "op" => "or", "lhs" => lhs, "rhs" => rhs }
      end
      [lhs, rest]
    end

    def parse_and(tokens)
      lhs, rest = parse_cmp(tokens)
      while rest.first == "&&"
        rhs, rest = parse_cmp(rest[1..])
        lhs = { "kind" => "bin", "op" => "and", "lhs" => lhs, "rhs" => rhs }
      end
      [lhs, rest]
    end

    def parse_cmp(tokens)
      lhs, rest = parse_add(tokens)
      if %w[== < <=].include?(rest.first)
        op = { "==" => "eq", "<" => "lt", "<=" => "le" }.fetch(rest.first)
        rhs, rest = parse_add(rest[1..])
        return [{ "kind" => "bin", "op" => op, "lhs" => lhs, "rhs" => rhs }, rest]
      end
      [lhs, rest]
    end

    def parse_add(tokens)
      lhs, rest = parse_mul(tokens)
      while %w[+ -].include?(rest.first)
        op = rest.first == "+" ? "add" : "sub"
        rhs, rest = parse_mul(rest[1..])
        lhs = { "kind" => "bin", "op" => op, "lhs" => lhs, "rhs" => rhs }
      end
      [lhs, rest]
    end

    def parse_mul(tokens)
      lhs, rest = parse_unary(tokens)
      while %w[* / %].include?(rest.first)
        op = { "*" => "mul", "/" => "div", "%" => "mod" }.fetch(rest.first)
        rhs, rest = parse_unary(rest[1..])
        lhs = { "kind" => "bin", "op" => op, "lhs" => lhs, "rhs" => rhs }
      end
      [lhs, rest]
    end

    def parse_unary(tokens)
      if tokens.first == "-"
        sub, rest = parse_unary(tokens[1..])
        return [{ "kind" => "neg", "expr" => sub }, rest]
      elsif tokens.first == "!"
        sub, rest = parse_unary(tokens[1..])
        return [{ "kind" => "not", "expr" => sub }, rest]
      end
      parse_primary(tokens)
    end

    def parse_primary(tokens)
      tok = tokens.first
      raise AdapterSDK::UnsupportedSyntax, "unexpected EOF" if tok.nil?
      if tok == :go_func
        header = [:go_func, "(", ")", [:var, "int64"], "{", :go_if]
        raise AdapterSDK::UnsupportedSyntax, "expected Go int64 function" unless tokens.first(6) == header
        cond, rest = parse_ternary(tokens.drop(6))
        raise AdapterSDK::UnsupportedSyntax, "expected Go true branch" unless rest.first(2) == ["{", :go_return]
        yes, rest = parse_ternary(rest.drop(2))
        raise AdapterSDK::UnsupportedSyntax, "expected Go fallback" unless rest.first(3) == ["}", ";", :go_return]
        no, rest = parse_ternary(rest.drop(3))
        raise AdapterSDK::UnsupportedSyntax, "expected Go invocation" unless rest.first(3) == ["}", "(", ")"]
        return [{ "kind" => "ite", "cond" => cond, "then" => yes, "else" => no }, rest.drop(3)]
      elsif tok == :if
        cond, rest = parse_ternary(tokens[1..])
        raise AdapterSDK::UnsupportedSyntax, "expected '{'" unless rest.first == "{"
        thn, rest2 = parse_ternary(rest[1..])
        raise AdapterSDK::UnsupportedSyntax, "expected '}'" unless rest2.first == "}"
        raise AdapterSDK::UnsupportedSyntax, "expected 'else'" unless rest2[1] == :else
        raise AdapterSDK::UnsupportedSyntax, "expected '{'" unless rest2[2] == "{"
        els, rest3 = parse_ternary(rest2[3..])
        raise AdapterSDK::UnsupportedSyntax, "expected '}'" unless rest3.first == "}"
        return [{ "kind" => "ite", "cond" => cond, "then" => thn, "else" => els }, rest3[1..]]
      elsif tok == "("
        inner, rest = parse_ternary(tokens[1..])
        raise AdapterSDK::UnsupportedSyntax, "expected ')'" unless rest.first == ")"
        return [inner, rest[1..]]
      elsif tok.is_a?(Array)
        case tok[0]
        when :int, :bool, :str then [{ "kind" => "lit", "value" => tok[1] }, tokens[1..]]
        when :var then [{ "kind" => "var", "name" => tok[1] }, tokens[1..]]
        else raise AdapterSDK::UnsupportedSyntax, "unexpected token: #{tok.inspect}"
        end
      else
        raise AdapterSDK::UnsupportedSyntax, "unexpected token: #{tok.inspect}"
      end
    end

    def collect_vars(node, acc = [])
      AdapterSDK.validate_ir_node!(node, acc)
      acc.uniq
    end

    # --- Emitters ---

    def emit_expr(node, lang)
      case node["kind"]
      when "lit"
        v = node["value"]
        if v.nil?
          return "None" if lang == "python"
          return "nil" if lang == "ruby"
          raise AdapterSDK::UnsupportedSyntax, "null emission is not defined for #{lang}"
        end
        return JSON.generate(v) if %w[python javascript typescript].include?(lang) && v.is_a?(String)
        v.is_a?(String) ? v.dump : (lang == "python" && (v == true || v == false) ? (v ? "True" : "False") : v.to_s)
      when "var" then lang == "perl" ? "$#{node['name']}" : node["name"]
      when "neg" then "(-#{emit_expr(node['expr'], lang)})"
      when "not"
        lang == "python" ? "(not #{emit_expr(node['expr'], lang)})" : "(!#{emit_expr(node['expr'], lang)})"
      when "bin"
        op = node["op"]
        sym = case op
              when "add" then "+"
              when "sub" then "-"
              when "mul" then "*"
              when "div" then lang == "vbscript" ? "\\" : (%w[python lua].include?(lang) ? "//" : "/")
              when "mod" then "%"
              when "eq" then lang == "typescript" || lang == "javascript" ? "===" : (lang == "sql" ? "=" : "==")
              when "lt" then "<"
              when "le" then "<="
              when "and" then lang == "visual_basic" ? "AndAlso" : (lang == "vbscript" ? "And" : (lang == "fortran" ? ".and." : (%w[python sql lua].include?(lang) ? "and" : "&&")))
              when "or" then lang == "vbscript" ? "Or" : (lang == "fortran" ? ".or." : (%w[python sql lua].include?(lang) ? "or" : "||"))
              end
        "(#{emit_expr(node['lhs'], lang)} #{sym} #{emit_expr(node['rhs'], lang)})"
      when "ite"
        if lang == "python"
          "(#{emit_expr(node['then'], lang)} if #{emit_expr(node['cond'], lang)} else #{emit_expr(node['else'], lang)})"
        elsif %w[kotlin scala].include?(lang)
          "(if #{emit_expr(node['cond'], lang)} #{emit_expr(node['then'], lang)} else #{emit_expr(node['else'], lang)})"
        elsif lang == "fortran"
          "merge(#{emit_expr(node['then'], lang)}, #{emit_expr(node['else'], lang)}, #{emit_expr(node['cond'], lang)})"
        elsif lang == "lua"
          "((#{emit_expr(node['cond'], lang)} and #{emit_expr(node['then'], lang)}) or #{emit_expr(node['else'], lang)})"
        elsif lang == "visual_basic"
          "If(#{emit_expr(node['cond'], lang)}, #{emit_expr(node['then'], lang)}, #{emit_expr(node['else'], lang)})"
        elsif lang == "vbscript"
          "FeeIf(#{emit_expr(node['cond'], lang)}, #{emit_expr(node['then'], lang)}, #{emit_expr(node['else'], lang)})"
        elsif lang == "ruby"
          "(if #{emit_expr(node['cond'], lang)} then #{emit_expr(node['then'], lang)} else #{emit_expr(node['else'], lang)} end)"
        elsif lang == "go"
          "func() int64 { if #{emit_expr(node['cond'], lang)} { return #{emit_expr(node['then'], lang)} }; return #{emit_expr(node['else'], lang)} }()"
        elsif lang == "rust"
          "(if #{emit_expr(node['cond'], lang)} { #{emit_expr(node['then'], lang)} } else { #{emit_expr(node['else'], lang)} })"
        elsif lang == "sql"
          "(CASE WHEN #{emit_expr(node['cond'], lang)} THEN #{emit_expr(node['then'], lang)} ELSE #{emit_expr(node['else'], lang)} END)"
        else
          "(#{emit_expr(node['cond'], lang)} ? #{emit_expr(node['then'], lang)} : #{emit_expr(node['else'], lang)})"
        end
      else
        raise AdapterSDK::UnsupportedSyntax, "cannot emit #{node['kind']} for #{lang}"
      end
    end

    # --- Native Oracles ---

    def run_ruby_native(expr, env)
      Dir.mktmpdir("ml50-rb-") do |dir|
        script = File.join(dir, "prog.rb")
        assigns = env.map { |k, v| "#{k} = #{v.inspect}" }.join("\n")
        File.write(script, "require 'json'\n#{assigns}\nputs JSON.generate({ status: 'ok', value: (#{expr}) })\n")
        res = AdapterSDK.run_sandboxed([RUBY_BIN, script])
        return parse_native_json(res)
      end
    end

    def run_python_native(expr, env)
      Dir.mktmpdir("ml50-py-") do |dir|
        script = File.join(dir, "prog.py")
        env_json = JSON.generate(env)
        File.write(script, "import json\nlocals().update(json.loads(#{env_json.dump}))\nprint(json.dumps({'status': 'ok', 'value': (#{expr})}))\n")
        res = AdapterSDK.run_sandboxed([PYTHON_BIN, script])
        return parse_native_json(res)
      end
    end

    def run_node_native(expr, env, typescript: false)
      Dir.mktmpdir("ml50-js-") do |dir|
        ext = typescript ? "ts" : "mjs"
        script = File.join(dir, "prog.#{ext}")
        decls = env.map do |k, v|
          if typescript
            ty = v.is_a?(Numeric) ? "number" : (v == true || v == false ? "boolean" : "string")
            "const #{k}: #{ty} = #{JSON.generate(v)};"
          else
            "const #{k} = #{JSON.generate(v)};"
          end
        end.join("\n")
        # JSON.stringify collapses -0 to 0 and nonfinite numbers to null.
        # Evaluate the expression once, outside the observer's lexical scope.
        File.write(script, <<~JS)
          #{decls}
          ((result#{typescript ? ": unknown" : ""}) => {
            if (typeof result === "number" && !Number.isFinite(result)) {
              throw new RangeError("nonfinite native observation");
            }
            console.log(Object.is(result, -0)
              ? '{"status":"ok","value":-0.0}'
              : JSON.stringify({status: "ok", value: result}));
          })(#{expr});
        JS
        res = AdapterSDK.run_sandboxed([NODE_BIN, script])
        return parse_native_json(res)
      end
    end

    def run_c_native(expr, env, types, cpp: false)
      Dir.mktmpdir("ml50-c-") do |dir|
        src = File.join(dir, cpp ? "prog.cpp" : "prog.c")
        exe = File.join(dir, Gem.win_platform? ? "prog.exe" : "prog")
        decls = env.map { |k, v| "  int #{k} = #{v == true ? 1 : (v == false ? 0 : v.to_i)};" }.join("\n")
        is_bool = types["__return__"] == "bool"
        fmt = is_bool ? 'printf("{\"status\":\"ok\",\"value\":%s}\n", (res ? "true" : "false"));' : 'printf("{\"status\":\"ok\",\"value\":%d}\n", res);'
        File.write(src, "#include <stdio.h>\n#include <stdbool.h>\nint main(void) {\n#{decls}\n  int res = (#{expr});\n  #{fmt}\n  return 0;\n}\n")
        compiler = cpp ? [CXX_BIN, "-std=c++20"] : [GCC_BIN, "-std=c17"]
        comp = AdapterSDK.run_sandboxed([*compiler, src, "-O2", "-o", exe])
        return comp unless comp["status"] == "ok"
        parse_native_json(AdapterSDK.run_sandboxed([exe]))
      end
    end

    def run_rust_native(expr, env, types)
      Dir.mktmpdir("ml50-rs-") do |dir|
        src = File.join(dir, "prog.rs")
        exe = File.join(dir, Gem.win_platform? ? "prog.exe" : "prog")
        decls = env.map do |k, v|
          ty = (v == true || v == false) ? "bool" : "i64"
          "  let #{k}: #{ty} = #{v};"
        end.join("\n")
        ir = parse_infix_expr(expr, "rust")
        rust_expr = emit_expr(ir, "rust")
        File.write(src, "fn main() {\n#{decls}\n  let res = (#{rust_expr});\n  println!(\"{{\\\"status\\\":\\\"ok\\\",\\\"value\\\":{}}}\", res);\n}\n")
        comp = AdapterSDK.run_sandboxed([RUSTC_BIN, src, "-o", exe])
        return comp unless comp["status"] == "ok"
        parse_native_json(AdapterSDK.run_sandboxed([exe]))
      end
    end

    def run_java_native(expr, env, _types)
      Dir.mktmpdir("ml50-java-") do |dir|
        src = File.join(dir, "Main.java")
        decls = env.map do |k, v|
          ty = (v == true || v == false) ? "boolean" : "int"
          "    #{ty} #{k} = #{v};"
        end.join("\n")
        File.write(src, "public class Main {\n  public static void main(String[] args) {\n#{decls}\n    System.out.println(\"{\\\"status\\\":\\\"ok\\\",\\\"value\\\":\" + (#{expr}) + \"}\");\n  }\n}\n")
        comp = AdapterSDK.run_sandboxed([JAVAC_BIN, src])
        return comp unless comp["status"] == "ok"
        parse_native_json(AdapterSDK.run_sandboxed([JAVA_BIN, "-cp", dir, "Main"]))
      end
    end

    VB_PROJECT = <<~'XML'.freeze
      <Project Sdk="Microsoft.NET.Sdk">
        <PropertyGroup>
          <OutputType>Exe</OutputType>
          <TargetFramework>net8.0</TargetFramework>
          <LangVersion>16.9</LangVersion>
          <OptionStrict>On</OptionStrict>
          <RemoveIntegerChecks>false</RemoveIntegerChecks>
          <RestoreSources>$(MSBuildProjectDirectory)</RestoreSources>
          <NuGetAudit>false</NuGetAudit>
        </PropertyGroup>
      </Project>
    XML

    CSHARP_PROJECT = <<~'XML'.freeze
      <Project Sdk="Microsoft.NET.Sdk">
        <PropertyGroup>
          <OutputType>Exe</OutputType>
          <TargetFramework>net8.0</TargetFramework>
          <LangVersion>12</LangVersion>
          <CheckForOverflowUnderflow>false</CheckForOverflowUnderflow>
          <RestoreSources>$(MSBuildProjectDirectory)</RestoreSources>
          <NuGetAudit>false</NuGetAudit>
        </PropertyGroup>
      </Project>
    XML

    def run_csharp_native(expr, env, types)
      Dir.mktmpdir("ml50-csharp-") do |dir|
        project = File.join(dir, "Oracle.csproj")
        File.write(project, CSHARP_PROJECT)
        declarations = env.map do |name, value|
          valid = (types[name] == "int" && value.is_a?(Integer) && value.between?(-2**31, 2**31 - 1)) ||
                  (types[name] == "bool" && [true, false].include?(value))
          unless valid && /\A[A-Za-z_][A-Za-z0-9_]*\z/.match?(name)
            raise AdapterSDK::UnsupportedSyntax, "expected a typed C# int or bool parameter"
          end
          "#{types[name]} #{name} = #{value};"
        end
        File.write(File.join(dir, "Program.cs"), <<~CS)
          #{declarations.join("\n")}
          var result = (#{expr});
          System.Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new { status = "ok", value = result }));
        CS
        build = AdapterSDK.run_sandboxed([DOTNET_BIN, "build", project, "--nologo", "-o", File.join(dir, "out")],
                                         timeout_seconds: 60)
        return build unless build["status"] == "ok"

        parse_native_json(AdapterSDK.run_sandboxed([DOTNET_BIN, File.join(dir, "out", "Oracle.dll")]))
      end
    end

    def run_sql_native(expr, env)
      begin
        require "sqlite3"
      rescue LoadError => e
        return { "status" => "unavailable", "stderr" => e.message }
      end
      db = SQLite3::Database.new(":memory:")
      sql = expr.dup
      env.each do |k, v|
        lit = v == true ? "1" : (v == false ? "0" : (v.is_a?(String) ? "'#{v.gsub("'", "''")}'" : v.to_s))
        sql.gsub!(/\b#{Regexp.escape(k)}\b/, lit)
      end
      val = db.get_first_value("SELECT (#{sql})")
      { "status" => "ok", "value" => val }
    rescue StandardError => e
      { "status" => "error", "stderr" => e.message }
    end

    def run_go_native(expr, env, _types)
      Dir.mktmpdir("ml50-go-") do |dir|
        src = File.join(dir, "main.go")
        decls = env.map { |k, v| "  var #{k} #{v.is_a?(Integer) ? 'int64' : 'bool'} = #{v}" }.join("\n")
        File.write(src, "package main\nimport (\n  \"encoding/json\"\n  \"fmt\"\n)\nfunc main() {\n#{decls}\n  b, _ := json.Marshal(map[string]any{\"status\":\"ok\",\"value\":(#{expr})})\n  fmt.Println(string(b))\n}\n")
        parse_native_json(AdapterSDK.run_sandboxed([GO_BIN, "run", src]))
      end
    end

    def run_powershell_native(expr, env)
      decls = env.map { |k, v| "$#{k} = #{v == true ? '$true' : (v == false ? '$false' : v.inspect)}" }.join("; ")
      ir = parse_infix_expr(expr, "powershell")
      ps_expr = emit_powershell(ir)
      cmd = "#{decls}; $r = #{ps_expr}; @{status='ok';value=$r} | ConvertTo-Json -Compress"
      parse_native_json(AdapterSDK.run_sandboxed(["powershell", "-NoProfile", "-Command", cmd]))
    end

    def emit_powershell(node)
      case node["kind"]
      when "lit" then node["value"] == true ? "$true" : (node["value"] == false ? "$false" : node["value"].inspect)
      when "var" then "$#{node['name']}"
      when "neg" then "(-#{emit_powershell(node['expr'])})"
      when "not" then "(-not #{emit_powershell(node['expr'])})"
      when "bin"
        op = { "add" => "+", "sub" => "-", "mul" => "*", "div" => "/", "mod" => "%", "eq" => "-eq", "lt" => "-lt", "le" => "-le", "and" => "-and", "or" => "-or" }.fetch(node["op"])
        "(#{emit_powershell(node['lhs'])} #{op} #{emit_powershell(node['rhs'])})"
      when "ite"
        "$(if #{emit_powershell(node['cond'])} { #{emit_powershell(node['then'])} } else { #{emit_powershell(node['else'])} })"
      end
    end

    def parse_native_json(res)
      return res unless res["status"] == "ok"
      parsed = JSON.parse(res["stdout"].strip)
      unless parsed.is_a?(Hash) && parsed["status"] == "ok" && parsed.key?("value")
        return { "status" => "error", "stderr" => "native execution did not produce a successful value" }
      end
      { "status" => "ok", "value" => parsed["value"] }
    rescue JSON::ParserError => e
      { "status" => "error", "stderr" => "invalid native output: #{e.message}" }
    end
  end
end
