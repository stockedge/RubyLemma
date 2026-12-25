#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "open3"
require "tempfile"

ROOT = File.expand_path("..", __dir__)
ORACLE_LEAN = File.join(ROOT, "test", "ruby_lean_bridge_oracle.lean")

def find_ruby4_bin
  candidates = [ENV["RUBY_BIN"], ENV["RUBY"], `which ruby 2>/dev/null`.strip].compact.reject(&:empty?)
  if system("command -v mise >/dev/null 2>&1")
    mise_root = `mise where ruby@4.0.10 2>/dev/null`.strip
    candidates << File.join(mise_root, "bin", "ruby") unless mise_root.empty?
  end
  candidates.find do |bin|
    next false unless File.executable?(bin)

    ver, st = Open3.capture2(bin, "-e", "print RUBY_VERSION")
    st.success? && Gem::Version.new(ver) >= Gem::Version.new("4.0.0")
  end
end

RUBY4_BIN = find_ruby4_bin || abort("CRuby >= 4.0 is required for RubyLeanBridge differential test")
puts "Using CRuby: #{RUBY4_BIN} (#{`#{RUBY4_BIN} -v`.strip})"

def to_ruby_expr(node)
  case node.fetch("op")
  when "int"
    "(#{node.fetch('val')})"
  when "bool"
    node.fetch("val") ? "true" : "false"
  when "var"
    node.fetch("name")
  when "neg"
    "(-(#{to_ruby_expr(node.fetch('a'))}))"
  when "not"
    "(!(#{to_ruby_expr(node.fetch('a'))}))"
  when "add"
    "(#{to_ruby_expr(node.fetch('l'))} + #{to_ruby_expr(node.fetch('r'))})"
  when "sub"
    "(#{to_ruby_expr(node.fetch('l'))} - #{to_ruby_expr(node.fetch('r'))})"
  when "mul"
    "(#{to_ruby_expr(node.fetch('l'))} * #{to_ruby_expr(node.fetch('r'))})"
  when "ediv"
    "(#{to_ruby_expr(node.fetch('l'))} / #{to_ruby_expr(node.fetch('r'))})"
  when "emod"
    "(#{to_ruby_expr(node.fetch('l'))} % #{to_ruby_expr(node.fetch('r'))})"
  when "lt"
    "(#{to_ruby_expr(node.fetch('l'))} < #{to_ruby_expr(node.fetch('r'))})"
  when "le"
    "(#{to_ruby_expr(node.fetch('l'))} <= #{to_ruby_expr(node.fetch('r'))})"
  when "gt"
    "(#{to_ruby_expr(node.fetch('l'))} > #{to_ruby_expr(node.fetch('r'))})"
  when "ge"
    "(#{to_ruby_expr(node.fetch('l'))} >= #{to_ruby_expr(node.fetch('r'))})"
  when "eq", "beq"
    "(#{to_ruby_expr(node.fetch('l'))} == #{to_ruby_expr(node.fetch('r'))})"
  when "and"
    "(#{to_ruby_expr(node.fetch('l'))} && #{to_ruby_expr(node.fetch('r'))})"
  when "or"
    "(#{to_ruby_expr(node.fetch('l'))} || #{to_ruby_expr(node.fetch('r'))})"
  when "ite"
    "(if #{to_ruby_expr(node.fetch('c'))} then #{to_ruby_expr(node.fetch('t'))} else #{to_ruby_expr(node.fetch('f'))} end)"
  when "let"
    "(#{node.fetch('name')} = #{to_ruby_expr(node.fetch('rhs'))}; #{to_ruby_expr(node.fetch('body'))})"
  else
    raise "cannot render non-bridge expr #{node.inspect}"
  end
end

def int_node(v); { "op" => "int", "val" => v }; end
def bool_node(v); { "op" => "bool", "val" => v }; end
def var_node(n); { "op" => "var", "name" => n }; end
def un_node(op, a); { "op" => op, "a" => a }; end
def bin_node(op, l, r); { "op" => op, "l" => l, "r" => r }; end
def ite_node(c, t, f); { "op" => "ite", "c" => c, "t" => t, "f" => f }; end
def let_node(name, rhs, body); { "op" => "let", "name" => name, "rhs" => rhs, "body" => body }; end

fixed_accepted = [
  {
    "name" => "neg_div_mod_identity",
    "expr" => let_node("a", int_node(-17),
                       bin_node("add",
                                bin_node("mul", bin_node("ediv", var_node("a"), int_node(5)), int_node(5)),
                                bin_node("emod", var_node("a"), int_node(5))))
  },
  {
    "name" => "all_int_comparisons_and_bool_ops",
    "expr" => let_node("x", int_node(-7),
                       let_node("y", int_node(5),
                                bin_node("and",
                                         bin_node("and",
                                                  bin_node("lt", var_node("x"), var_node("y")),
                                                  bin_node("le", var_node("x"), var_node("x"))),
                                         bin_node("and",
                                                  bin_node("gt", var_node("y"), var_node("x")),
                                                  bin_node("and",
                                                           bin_node("ge", var_node("y"), int_node(5)),
                                                           un_node("not", bin_node("eq", var_node("x"), var_node("y"))))))))
  },
  {
    "name" => "short_circuit_and_false_with_unused_let",
    "expr" => bin_node("and",
                       bool_node(false),
                       let_node("tmp", bool_node(true), var_node("tmp")))
  },
  {
    "name" => "short_circuit_or_true_with_unused_let",
    "expr" => bin_node("or",
                       bool_node(true),
                       let_node("tmp", bool_node(false), var_node("tmp")))
  },
  {
    "name" => "nested_sequential_let_shadow_and_branch",
    "expr" => let_node("x", int_node(10),
                       bin_node("add",
                                var_node("x"),
                                ite_node(
                                  bin_node("beq", bool_node(true), bool_node(false)),
                                  int_node(999),
                                  let_node("y",
                                           let_node("x", int_node(3), bin_node("add", var_node("x"), int_node(1))),
                                           bin_node("mul", var_node("y"), int_node(2)))
                                )))
  }
]

def gen_int_expr(rng, env_vars, depth, next_var_id)
  if depth <= 0 || (env_vars.any? && rng.rand(5) == 0)
    ints = env_vars.select { |_, ty| ty == :int }.map(&:first)
    return [var_node(ints[rng.rand(ints.length)]), next_var_id] if !ints.empty? && rng.rand(2) == 0

    return [int_node(rng.rand(-30..30)), next_var_id]
  end
  choice = rng.rand(7)
  case choice
  when 0
    a, next_var_id = gen_int_expr(rng, env_vars, depth - 1, next_var_id)
    [un_node("neg", a), next_var_id]
  when 1, 2, 3
    op = %w[add sub mul][choice - 1]
    l, next_var_id = gen_int_expr(rng, env_vars, depth - 1, next_var_id)
    r, next_var_id = gen_int_expr(rng, env_vars, depth - 1, next_var_id)
    [bin_node(op, l, r), next_var_id]
  when 4
    op = rng.rand(2) == 0 ? "ediv" : "emod"
    l, next_var_id = gen_int_expr(rng, env_vars, depth - 1, next_var_id)
    d = rng.rand(1..9)
    [bin_node(op, l, int_node(d)), next_var_id]
  when 5
    c, next_var_id = gen_bool_expr(rng, env_vars, depth - 1, next_var_id)
    t, next_var_id = gen_int_expr(rng, env_vars, depth - 1, next_var_id)
    f, next_var_id = gen_int_expr(rng, env_vars, depth - 1, next_var_id)
    [ite_node(c, t, f), next_var_id]
  else
    name = "v#{next_var_id}"
    next_var_id += 1
    if rng.rand(2) == 0
      rhs, next_var_id = gen_int_expr(rng, env_vars, depth - 1, next_var_id)
      body, next_var_id = gen_int_expr(rng, env_vars + [[name, :int]], depth - 1, next_var_id)
    else
      rhs, next_var_id = gen_bool_expr(rng, env_vars, depth - 1, next_var_id)
      body, next_var_id = gen_int_expr(rng, env_vars + [[name, :bool]], depth - 1, next_var_id)
    end
    [let_node(name, rhs, body), next_var_id]
  end
end

def gen_bool_expr(rng, env_vars, depth, next_var_id)
  if depth <= 0
    bools = env_vars.select { |_, ty| ty == :bool }.map(&:first)
    return [var_node(bools[rng.rand(bools.length)]), next_var_id] if !bools.empty? && rng.rand(2) == 0

    return [bool_node(rng.rand(2) == 0), next_var_id]
  end
  choice = rng.rand(6)
  case choice
  when 0
    a, next_var_id = gen_bool_expr(rng, env_vars, depth - 1, next_var_id)
    [un_node("not", a), next_var_id]
  when 1, 2
    op = %w[lt le gt ge eq][rng.rand(5)]
    l, next_var_id = gen_int_expr(rng, env_vars, depth - 1, next_var_id)
    r, next_var_id = gen_int_expr(rng, env_vars, depth - 1, next_var_id)
    [bin_node(op, l, r), next_var_id]
  when 3, 4
    op = %w[beq and or][rng.rand(3)]
    l, next_var_id = gen_bool_expr(rng, env_vars, depth - 1, next_var_id)
    r, next_var_id = gen_bool_expr(rng, env_vars, depth - 1, next_var_id)
    [bin_node(op, l, r), next_var_id]
  else
    c, next_var_id = gen_bool_expr(rng, env_vars, depth - 1, next_var_id)
    t, next_var_id = gen_bool_expr(rng, env_vars, depth - 1, next_var_id)
    f, next_var_id = gen_bool_expr(rng, env_vars, depth - 1, next_var_id)
    [ite_node(c, t, f), next_var_id]
  end
end

seed = Integer(ENV.fetch("SEED", "20261207"))
rng = Random.new(seed)
random_accepted = (0...40).map do |idx|
  expr, = idx.even? ? gen_int_expr(rng, [], 3, 0) : gen_bool_expr(rng, [], 3, 0)
  { "name" => "rand_#{idx}", "expr" => expr }
end

rejected_cases = [
  { "name" => "reject_zero_div", "expr" => bin_node("ediv", int_node(5), int_node(0)) },
  { "name" => "reject_neg_mod", "expr" => bin_node("emod", int_node(5), int_node(-2)) },
  { "name" => "reject_str_append", "expr" => { "op" => "str_append" } },
  { "name" => "reject_call", "expr" => { "op" => "call" } },
  { "name" => "reject_ctor", "expr" => { "op" => "ctor" } },
  {
    "name" => "reject_outer_clobber",
    "expr" => let_node("x", int_node(9),
                       bin_node("add", let_node("x", int_node(1), var_node("x")), var_node("x")))
  }
]

all_cases = fixed_accepted + random_accepted + rejected_cases
accepted_map = (fixed_accepted + random_accepted).to_h { |c| [c.fetch("name"), c.fetch("expr")] }
rejected_names = rejected_cases.map { |c| c.fetch("name") }

Tempfile.create(["scalar-bool-diff", ".json"]) do |tmp|
  tmp.write(JSON.generate(all_cases))
  tmp.flush

  stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--run", ORACLE_LEAN, tmp.path, chdir: ROOT)
  unless status.success?
    warn stdout
    warn stderr
    abort "Lean scalar/bool bridge oracle failed"
  end

  lean_results = JSON.parse(stdout)
  ruby_scripts = accepted_map.map do |name, expr|
    "#{JSON.generate(name)} => (#{to_ruby_expr(expr)})"
  end
  ruby_code = "require 'json'\nputs JSON.generate({ #{ruby_scripts.join(', ')} })\n"
  r_out, r_err, r_st = Open3.capture3(RUBY4_BIN, "-e", ruby_code)
  unless r_st.success?
    warn r_err
    abort "CRuby 4.0 evaluation failed"
  end
  cruby_results = JSON.parse(r_out)

  lean_by_name = lean_results.to_h { |row| [row.fetch("name"), row] }
  accepted_map.each_key do |name|
    row = lean_by_name.fetch(name)
    abort "Expected #{name} to embed cleanly, got #{row.inspect}" unless row.fetch("embedded") == true

    lean_val = row.fetch("value")
    ruby_val = cruby_results.fetch(name)
    unless lean_val == ruby_val
      abort "CRuby 4.0 vs Lean Bridge parity mismatch on #{name}: lean=#{lean_val.inspect}, cruby=#{ruby_val.inspect}"
    end
  end

  rejected_names.each do |name|
    row = lean_by_name.fetch(name)
    abort "Expected #{name} to be rejected fail-closed, got #{row.inspect}" unless row.fetch("embedded") == false
  end

  puts "RubyLeanBridge ScalarBool differential test passed: #{accepted_map.size} agreed (evalCore == evalRuby == RubyCore CESK == CRuby 4.0), #{rejected_names.size} fail-closed rejections (seed=#{seed})."
end
