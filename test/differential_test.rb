#!/usr/bin/env ruby
# frozen_string_literal: true

# Differential test of the generated Ruby against Lean, plus boundary, security and regression checks.
#
# `lean_oracle` evaluates each vector with native Lean, the Core IR (`evalCore`) and the Ruby subset
# semantics (`evalRuby`) and fails unless the three agree; this script then runs the generated Ruby
# on the same vectors and compares. A pass means "tested equal on the vectors below" (the fixed
# boundary vectors and the seeded random ones), not a proof that the Ruby matches Lean everywhere.

abort "Ruby >= 3.2 is required (found #{RUBY_VERSION})" unless Gem::Version.new(RUBY_VERSION) >= Gem::Version.new("3.2")

# The oracle JSON and the generated sources contain non-ASCII text, so do not depend on the caller's LC_ALL
# (under LC_ALL=C the child process output would be tagged US-ASCII and fail to parse). Ruby warns about
# this assignment under -w, which would make the suite's zero-warning rule unusable for the file itself.
original_verbose = $VERBOSE
$VERBOSE = nil
Encoding.default_external = Encoding::UTF_8
$VERBOSE = original_verbose

require "json"
require "open3"
require "set"
require "timeout"
require "tmpdir"

ROOT = File.expand_path("..", __dir__)
VERIFIED_DIR = File.join(ROOT, "rails_example", "app", "verified")

def snake_case(name)
  name.gsub(/([A-Z]+)([A-Z][a-z])/, '\1_\2').gsub(/([a-z0-9])([A-Z])/, '\1_\2').downcase
end

# Fixed by default so that plain runs are reproducible; set SEED to try other vectors. Parsed
# first so that an invalid SEED fails before the slow checks, and printed first so that a failure anywhere
# below can be reproduced with the same random vectors.
DEFAULT_RANDOM_SEED = 2026_11_30
RANDOM_SEED = Integer(ENV.fetch("SEED", DEFAULT_RANDOM_SEED.to_s))
RANDOM_CASES_PER_SECTION = Integer(ENV.fetch("RANDOM_CASES", "300"))
puts "random seed: #{RANDOM_SEED} (rerun with SEED=#{RANDOM_SEED})"

EXAMPLE_NAMES = Dir.glob(File.join(ROOT, "Examples", "*.lean")).map { |path| File.basename(path, ".lean") }.sort.freeze

require File.join(VERIFIED_DIR, "lean_runtime")
EXAMPLE_NAMES.each { |name| require File.join(VERIFIED_DIR, snake_case(name)) }

# The public methods of each generated module; a new Example without an entry here fails below.
EXPECTED_PUBLIC_API = {
  "PaidLeave" => %i[remaining_leave carryover_days evaluate_leave_request],
  "Payroll" => %i[gross_salary overtime_pay calculate_pay_slip],
  "Authorization" => %i[authorize supervises authorize_leave],
  "ListAndOption" => %i[sum_list increment_all filter_positive int_div_mod_sum nat_div_mod_sum nat_shift_right
                        string_length string_byte_size option_add safe_divide_opt greet_user],
  "Shadowing" => %i[shadow],
  "EdgeCases" => %i[sum_list_tr get_prop_mid_b mi_or arith_showcase eval_expr_tree same_color total_ns_items swap_pair
                    token_code vec_sum sum_data increment_named_fields increment_named_variant format_int],
  "NestedStructs" => %i[invoice_grand_total_cents make_invoice add_money sum_coins wallet_total_cents is_yen_price
                        order_line_amount],
  "Recursion" => %i[opt_loop is_even is_odd sum_list sum tree_sum left_spine rev_onto collect_prefixes zigzag],
  "NameCollisions" => %i[span_total span_hash mk_span method_fn format_fn select_fn puts_fn private_fn include_fn test_fn
                         initialize_fn then_val tap_fn define_method_fn instance_variable_get_fn bump keep_even count_up
                         big_pow big_shl],
  "NeutralBusiness" => %i[gross spec_total impl_total],
  "StringPredicates" => %i[starts_with ends_with contains option_string_list_contains]
}.freeze

@assertions = 0
@exercised_methods = Set.new

def assert_eq(expected, actual, label)
  @assertions += 1
  return if expected == actual

  raise "FAIL [#{label}]: expected #{expected.inspect}, got #{actual.inspect}"
end

def assert_true(cond, label)
  @assertions += 1
  return if cond

  raise "FAIL [#{label}]: expected truthy"
end

# Other exception classes propagate unchanged, so an unexpected NoMemoryError or NoMethodError fails the run.
def assert_raises(klass, label, match:)
  @assertions += 1
  error = begin
    yield
    nil
  rescue klass => e
    e
  end
  raise "FAIL [#{label}]: expected #{klass} to be raised, but nothing was raised" if error.nil?
  raise "FAIL [#{label}]: message #{error.message.inspect} does not match #{match.inspect}" unless match.match?(error.message)

  error
end

# Every call whose result is compared with Lean or a reference goes through here, so that the final
# check can tell which exported methods no test ever reached.
def call_verified(mod, method_name, *args)
  @exercised_methods << [mod, method_name]
  mod.public_send(method_name, *args)
end

def elan_env
  { "PATH" => "#{File.expand_path("~/.elan/bin")}:#{ENV["PATH"]}" }
end

def run_oracle!(*args)
  stdout, stderr, status = Open3.capture3(elan_env, "lake", "exe", "lean_oracle", *args, chdir: ROOT)
  raise "lean_oracle failed (#{status.exitstatus}):\n#{stderr}" unless status.success?

  JSON.parse(stdout)
end

def run_report!(mod_name)
  stdout, stderr, status = Open3.capture3(
    elan_env, "lake", "exe", "lean_ruby", "report", "--module", mod_name,
    chdir: ROOT
  )
  raise "lean_ruby report failed for #{mod_name} (#{status.exitstatus}):\n#{stderr}" unless status.success?

  stdout
end

def ruby_decision_to_h(dec)
  case dec
  in PaidLeave::LeaveDecision::Approved[rem]
    { "tag" => "approved", "remaining_after" => rem }
  in PaidLeave::LeaveDecision::Rejected[rsn]
    { "tag" => "rejected", "reason" => rsn }
  end
end

def ruby_option_to_h(opt)
  case opt
  in LeanRuntime::Option::None
    { "tag" => "none" }
  in LeanRuntime::Option::Some[value:]
    { "tag" => "some", "value" => value }
  end
end

def to_ruby_option(val)
  val.nil? ? LeanRuntime::Option::None.new : LeanRuntime::Option::Some.new(value: val)
end

def to_ruby_emp_type(kind, rate)
  case kind
  when "full_time" then Payroll::EmploymentType::FullTime.new
  when "part_time" then Payroll::EmploymentType::PartTime.new(rate)
  when "contractor" then Payroll::EmploymentType::Contractor.new(rate)
  else raise "unknown emp_kind: #{kind}"
  end
end

def to_ruby_role(kind, dept)
  case kind
  when "admin" then Authorization::Role::Admin.new
  when "manager" then Authorization::Role::Manager.new(dept)
  when "member" then Authorization::Role::Member.new(dept)
  else raise "unknown role_kind: #{kind}"
  end
end

def to_ruby_action(kind, amount)
  case kind
  when "read" then Authorization::Action::Read.new
  when "approve" then Authorization::Action::Approve.new(amount)
  when "delete" then Authorization::Action::Delete.new
  else raise "unknown action_kind: #{kind}"
  end
end

def to_ruby_leave_action(kind)
  case kind
  when "view" then Authorization::LeaveAction::View.new
  when "request" then Authorization::LeaveAction::Request.new
  when "approve" then Authorization::LeaveAction::Approve.new
  else raise "unknown leave action: #{kind}"
  end
end

def to_ruby_leave_party(id, role_kind, role_dept)
  Authorization::LeaveParty.new(id, to_ruby_role(role_kind, role_dept))
end

ORACLE_SECTIONS = %w[paid_leave payroll authorization leave_authorization supervises list_and_option shadowing
                     edge_cases name_collisions neutral_business recursion nested_structs].freeze

# Vector kinds that the fixed oracle output must contain: a missing kind means the oracle silently stopped
# producing a whole class of vectors.
REQUIRED_ORACLE_KINDS = {
  "list_and_option" => %w[nat_list int_filter int_divmod nat_divmod nat_shr opt_add safe_div_opt greet string_size],
  "edge_cases" => %w[expr_tree token color prop_mid vec2 data ns_items named_fields named_variant arith mi_or swap_pair sum_list_tr format_int],
  "name_collisions" => %w[nat_pow_shl public],
  "recursion" => %w[parity sum_list option_loop rev_onto collect_prefixes zigzag tree],
  "nested_structs" => %w[invoice money wallet price order_line]
}.freeze

# Compares the generated Ruby with the value Lean produced for every vector in `payload`. The same
# function checks the fixed vectors and the seeded random ones; `origin` only names them in failures.
def verify_oracle_payload!(payload, origin)
  unknown_sections = payload.keys - ORACLE_SECTIONS
  raise "#{origin}: oracle returned unknown sections #{unknown_sections}" unless unknown_sections.empty?

  payload.fetch("paid_leave", []).each_with_index do |c, idx|
    label = "#{origin}.paid_leave[#{idx}]"
    pol = PaidLeave::LeavePolicy.new(c["max_carryover"], c["min_tenure_months"], c["allow_negative"])
    assert_eq(c["remaining"], call_verified(PaidLeave, :remaining_leave, c["total"], c["used"]), "#{label}.remaining")
    assert_eq(c["carryover"], call_verified(PaidLeave, :carryover_days, c["total"], pol), "#{label}.carryover")
    dec = call_verified(PaidLeave, :evaluate_leave_request, c["total"], c["used"], c["requested"], c["tenure"], pol)
    assert_eq(c["decision"], ruby_decision_to_h(dec), "#{label}.decision")
  end

  payload.fetch("payroll", []).each_with_index do |c, idx|
    inp = Payroll::PayrollInput.new(
      to_ruby_emp_type(c["emp_kind"], c["emp_rate"]),
      c["base"], c["overtime_hours"], c["overtime_rate"], c["tax_percent"], c["deduction"]
    )
    slip = call_verified(Payroll, :calculate_pay_slip, inp)
    actual = { "gross_pay" => slip.gross_pay, "tax_amount" => slip.tax_amount, "net_pay" => slip.net_pay }
    assert_eq(c["slip"], actual, "#{origin}.payroll[#{idx}].slip")
    assert_eq(c["gross_salary"], call_verified(Payroll, :gross_salary, inp), "#{origin}.payroll[#{idx}].gross_salary")
    assert_eq(c["overtime_pay"], call_verified(Payroll, :overtime_pay, c["overtime_hours"], c["overtime_rate"]), "#{origin}.payroll[#{idx}].overtime_pay")
  end

  payload.fetch("authorization", []).each_with_index do |c, idx|
    role = to_ruby_role(c["role_kind"], c["role_dept"])
    action = to_ruby_action(c["action_kind"], c["action_amount"])
    res = Authorization::Resource.new(c["res_dept"], c["res_archived"], c["res_limit"])
    assert_eq(c["allowed"], call_verified(Authorization, :authorize, role, action, res), "#{origin}.authorization[#{idx}].allowed")
  end

  payload.fetch("leave_authorization", []).each_with_index do |c, idx|
    actor = to_ruby_leave_party(c["actor_id"], c["actor_role_kind"], c["actor_role_dept"])
    owner = to_ruby_leave_party(c["owner_id"], c["owner_role_kind"], c["owner_role_dept"])
    allowed = call_verified(Authorization, :authorize_leave, actor, to_ruby_leave_action(c["action"]), owner)
    assert_eq(c["allowed"], allowed, "#{origin}.leave_authorization[#{idx}].allowed")
  end

  payload.fetch("supervises", []).each_with_index do |c, idx|
    supervisor = to_ruby_role(c["supervisor_kind"], c["supervisor_dept"])
    subordinate = to_ruby_role(c["subordinate_kind"], c["subordinate_dept"])
    assert_eq(c["allowed"], call_verified(Authorization, :supervises, supervisor, subordinate), "#{origin}.supervises[#{idx}].allowed")
  end

  payload.fetch("list_and_option", []).each_with_index do |c, idx|
    label = "#{origin}.list[#{idx}]"
    case c["kind"]
    when "nat_list"
      assert_eq(c["sum"], call_verified(ListAndOption, :sum_list, c["xs"]), "#{label}.sum_list")
      assert_eq(c["inc"], call_verified(ListAndOption, :increment_all, c["xs"]), "#{label}.increment_all")
    when "int_filter"
      assert_eq(c["filtered"], call_verified(ListAndOption, :filter_positive, c["xs"]), "#{label}.filter_positive")
    when "int_divmod"
      assert_eq(c["result"], call_verified(ListAndOption, :int_div_mod_sum, c["a"], c["b"]), "#{label}.int_div_mod_sum")
    when "nat_divmod"
      assert_eq(c["result"], call_verified(ListAndOption, :nat_div_mod_sum, c["a"], c["b"]), "#{label}.nat_div_mod_sum")
    when "nat_shr"
      assert_eq(c["result"], call_verified(ListAndOption, :nat_shift_right, c["a"], c["b"]), "#{label}.nat_shift_right")
    when "opt_add"
      assert_eq(c["result"], call_verified(ListAndOption, :option_add, to_ruby_option(c["opt"]), c["y"]), "#{label}.option_add")
    when "safe_div_opt"
      assert_eq(c["result"], ruby_option_to_h(call_verified(ListAndOption, :safe_divide_opt, c["a"], c["b"])), "#{label}.safe_divide_opt")
    when "greet"
      assert_eq(c["result"], call_verified(ListAndOption, :greet_user, c["name"], c["vip"]), "#{label}.greet_user")
    when "string_size"
      assert_eq(c["length"], call_verified(ListAndOption, :string_length, c["s"]), "#{label}.string_length")
      assert_eq(c["utf8_byte_size"], call_verified(ListAndOption, :string_byte_size, c["s"]), "#{label}.string_byte_size")
    else
      raise "unknown list_and_option oracle kind: #{c["kind"]}"
    end
  end

  payload.fetch("shadowing", []).each_with_index do |c, idx|
    assert_eq(c["result"], call_verified(Shadowing, :shadow, c["a"], c["b"]), "#{origin}.shadowing[#{idx}].shadow")
  end

  payload.fetch("edge_cases", []).each_with_index do |c, idx|
    label = "#{origin}.edge_cases[#{idx}]"
    case c["kind"]
    when "expr_tree"
      t1 = EdgeCases::ExprTree::Lit.new(7)
      t2 = EdgeCases::ExprTree::Add.new(
        EdgeCases::ExprTree::Lit.new(3),
        EdgeCases::ExprTree::Add.new(EdgeCases::ExprTree::Lit.new(10), EdgeCases::ExprTree::Lit.new(4))
      )
      assert_eq(c["e1"], call_verified(EdgeCases, :eval_expr_tree, t1), "#{label}.e1")
      assert_eq(c["e2"], call_verified(EdgeCases, :eval_expr_tree, t2), "#{label}.e2")
    when "token"
      assert_eq(c["eof"], call_verified(EdgeCases, :token_code, EdgeCases::Token::Eof.new), "#{label}.eof")
      assert_eq(c["tok42"], call_verified(EdgeCases, :token_code, EdgeCases::Token::Token.new(42)), "#{label}.tok42")
    when "color"
      assert_eq(c["same"], call_verified(EdgeCases, :same_color, EdgeCases::Color::Red.new, EdgeCases::Color::Red.new), "#{label}.same")
      assert_eq(c["diff"], call_verified(EdgeCases, :same_color, EdgeCases::Color::Red.new, EdgeCases::Color::Blue.new), "#{label}.diff")
    when "prop_mid"
      assert_eq(c["result"], call_verified(EdgeCases, :get_prop_mid_b, EdgeCases::PropMid.new(c["a"], c["b"])), "#{label}.prop_mid")
    when "vec2"
      assert_eq(c["result"], call_verified(EdgeCases, :vec_sum, EdgeCases::Vec2.new(c["x1"], c["x2"])), "#{label}.vec2")
    when "data"
      assert_eq(c["result"], call_verified(EdgeCases, :sum_data, EdgeCases::ExamplesEdgeCasesData.new(c["left"], c["right"])), "#{label}.data")
    when "ns_items"
      a = EdgeCases::Item.new(3, 100)
      b = EdgeCases::ExamplesEdgeCasesNsBItem.new(50, "box")
      assert_eq(c["result"], call_verified(EdgeCases, :total_ns_items, a, b), "#{label}.ns_items")
    when "named_fields"
      result = call_verified(EdgeCases, :increment_named_fields, EdgeCases::NamedFields.new(7, "label", true, -11))
      assert_eq(c["result"], [result.foo_bar, result.foo_bar_2, result.deconstruct_field, result.deconstruct_keys_field], "#{label}.named_fields")
    when "named_variant"
      result = call_verified(EdgeCases, :increment_named_variant, EdgeCases::NamedVariant::Values.new(7, "label", true, -11))
      assert_eq(c["result"], { "tag" => "values", "fields" => [result.foo_bar, result.foo_bar_2, result.deconstruct_field, result.deconstruct_keys_field] }, "#{label}.named_variant")
    when "arith"
      assert_eq(c["result"], call_verified(EdgeCases, :arith_showcase, c["n"], c["i"]), "#{label}.arith")
    when "mi_or"
      assert_eq(c["result"], call_verified(EdgeCases, :mi_or, c["a"], c["b"]), "#{label}.mi_or")
    when "swap_pair"
      swapped = call_verified(EdgeCases, :swap_pair, LeanRuntime::Prod.new(c["fst"], c["snd"]))
      assert_eq(c["result"], { "fst" => swapped.fst, "snd" => swapped.snd }, "#{label}.swap_pair")
    when "sum_list_tr"
      assert_eq(c["result"], call_verified(EdgeCases, :sum_list_tr, c["xs"], c["acc"]), "#{label}.sum_list_tr")
    when "format_int"
      assert_eq(c["result"], call_verified(EdgeCases, :format_int, c["i"]), "#{label}.format_int")
    else
      raise "unknown edge_cases oracle kind: #{c["kind"]}"
    end
  end

  payload.fetch("name_collisions", []).each_with_index do |c, idx|
    label = "#{origin}.name_collisions[#{idx}]"
    case c["kind"]
    when "nat_pow_shl"
      assert_eq(c["pow"], call_verified(NameCollisions, :big_pow, c["a"], c["b"]), "#{label}.big_pow")
      assert_eq(c["shl"], call_verified(NameCollisions, :big_shl, c["a"], c["b"]), "#{label}.big_shl")
    when "public"
      span = NameCollisions::Span.new(c.fetch("n"), c.fetch("a"), 1, 2, c.fetch("hash"), c.fetch("b"), 4)
      assert_eq(c.fetch("span_total"), call_verified(NameCollisions, :span_total, span), "#{label}.span_total")
      assert_eq(c.fetch("span_hash"), call_verified(NameCollisions, :span_hash, span), "#{label}.span_hash")
      made = call_verified(NameCollisions, :mk_span, c.fetch("n"), c.fetch("a"), c.fetch("hash"))
      made_json = { "end" => made.end_val, "endVal" => made.end_val_2, "fooBar" => made.foo_bar,
                    "foo_bar" => made.foo_bar_2, "hash" => made.hash_field,
                    "inspect" => made.inspect_field, "toH" => made.to_h_field }
      assert_eq(c.fetch("made"), made_json, "#{label}.mk_span")
      c.fetch("wrappers").each do |name, expected|
        generated_name = { "method" => :method_fn, "format" => :format_fn, "select" => :select_fn, "puts" => :puts_fn,
                           "private" => :private_fn, "include" => :include_fn, "test" => :test_fn,
                           "initialize" => :initialize_fn,
                           "then" => :then_val, "define_method" => :define_method_fn,
                           "tap" => :tap_fn,
                           "instance_variable_get" => :instance_variable_get_fn }.fetch(name, name.to_sym)
        assert_eq(expected, call_verified(NameCollisions, generated_name, c.fetch("n")), "#{label}.#{name}")
      end
      assert_eq(c.fetch("bump"), call_verified(NameCollisions, :bump, c.fetch("items")), "#{label}.bump")
      assert_eq(c.fetch("keep_even"), call_verified(NameCollisions, :keep_even, c.fetch("items")), "#{label}.keep_even")
      assert_eq(c.fetch("count_up"), call_verified(NameCollisions, :count_up, c.fetch("n")), "#{label}.count_up")
    else
      raise "unknown name_collisions oracle kind: #{c["kind"]}"
    end
  end

  payload.fetch("neutral_business", []).each_with_index do |c, idx|
    order = NeutralBusiness::Order.new(c["units"], c["unit_price"], c["discount"])
    label = "#{origin}.neutral_business[#{idx}]"
    assert_eq(c["gross"], call_verified(NeutralBusiness, :gross, order), "#{label}.gross")
    assert_eq(c["spec_total"], call_verified(NeutralBusiness, :spec_total, order), "#{label}.spec_total")
    assert_eq(c["impl_total"], call_verified(NeutralBusiness, :impl_total, order), "#{label}.impl_total")
    assert_eq(c["spec_total"], c["impl_total"], "#{label}.spec_total_eq_impl_total")
  end

  payload.fetch("recursion", []).each_with_index do |c, idx|
    label = "#{origin}.recursion[#{idx}]"
    case c.fetch("kind")
    when "parity"
      assert_eq(c.fetch("even"), call_verified(Recursion, :is_even, c.fetch("n")), "#{label}.even")
      assert_eq(c.fetch("odd"), call_verified(Recursion, :is_odd, c.fetch("n")), "#{label}.odd")
    when "sum_list"
      assert_eq(c.fetch("sum"), call_verified(Recursion, :sum_list, c.fetch("xs")), "#{label}.sum")
    when "option_loop"
      start = to_ruby_option(c.fetch("start"))
      actual = call_verified(Recursion, :opt_loop, c.fetch("n"), start)
      assert_eq(c.fetch("result"), ruby_option_to_h(actual), "#{label}.result")
    when "rev_onto"
      assert_eq(c.fetch("result"), call_verified(Recursion, :rev_onto, c.fetch("xs"), c.fetch("acc")), "#{label}.result")
    when "collect_prefixes"
      actual = call_verified(Recursion, :collect_prefixes, c.fetch("xs"), c.fetch("acc"), c.fetch("seen"))
      assert_eq(c.fetch("result"), actual, "#{label}.result")
    when "zigzag"
      actual = call_verified(Recursion, :zigzag, c.fetch("xs"), c.fetch("a"), c.fetch("b"))
      assert_eq(c.fetch("result"), { "fst" => actual.fst, "snd" => actual.snd }, "#{label}.result")
    when "tree"
      tree = recursion_tree_from_json(c.fetch("tree"))
      extended = call_verified(Recursion, :left_spine, c.fetch("depth"), tree)
      assert_eq(c.fetch("sum"), call_verified(Recursion, :tree_sum, tree), "#{label}.tree_sum")
      assert_eq(c.fetch("method_sum"), call_verified(Recursion, :sum, tree), "#{label}.method_sum")
      assert_eq(c.fetch("extended"), recursion_tree_to_json(extended), "#{label}.extended")
    else
      raise "unknown recursion oracle kind: #{c.fetch('kind')}"
    end
  end

  payload.fetch("nested_structs", []).each_with_index do |c, idx|
    label = "#{origin}.nested_structs[#{idx}]"
    case c.fetch("kind")
    when "invoice"
      invoice = NestedStructs::Invoice.new(c.fetch("cents"), c.fetch("tax"))
      assert_eq(c.fetch("total"), call_verified(NestedStructs, :invoice_grand_total_cents, invoice), "#{label}.total")
      made = call_verified(NestedStructs, :make_invoice, c.fetch("cents"))
      assert_eq(c.fetch("made"), { "cents" => made.total, "tax" => made.tax }, "#{label}.made")
    when "money"
      assert_eq(c.fetch("sum"), call_verified(NestedStructs, :add_money, c.fetch("a"), c.fetch("b")), "#{label}.sum")
    when "wallet"
      assert_eq(c.fetch("sum"), call_verified(NestedStructs, :sum_coins, c.fetch("coins")), "#{label}.sum")
      wallet = NestedStructs::Wallet.new(c.fetch("coins"), c.fetch("owner"))
      assert_eq(c.fetch("total"), call_verified(NestedStructs, :wallet_total_cents, wallet), "#{label}.total")
    when "price"
      currency = c.fetch("currency") == "yen" ? NestedStructs::Currency::Yen.new : NestedStructs::Currency::Usd.new
      price = NestedStructs::Price.new(currency, c.fetch("cents"))
      assert_eq(c.fetch("is_yen"), call_verified(NestedStructs, :is_yen_price, price), "#{label}.is_yen")
    when "order_line"
      line = NestedStructs::OrderLine.new(c.fetch("amount"), c.fetch("note"))
      assert_eq(c.fetch("result"), call_verified(NestedStructs, :order_line_amount, line), "#{label}.result")
    else
      raise "unknown nested_structs oracle kind: #{c.fetch('kind')}"
    end
  end
end

def recursion_tree_from_json(value)
  case value.fetch("tag")
  when "leaf" then Recursion::Tree::Leaf.new(value.fetch("value"))
  when "node" then Recursion::Tree::Node.new(recursion_tree_from_json(value.fetch("left")), recursion_tree_from_json(value.fetch("right")))
  else raise "unknown recursion tree tag: #{value.fetch('tag')}"
  end
end

def recursion_tree_to_json(tree)
  case tree
  when Recursion::Tree::Leaf then { "tag" => "leaf", "value" => tree.field_0 }
  when Recursion::Tree::Node then { "tag" => "node", "left" => recursion_tree_to_json(tree.field_0), "right" => recursion_tree_to_json(tree.field_1) }
  else raise "unknown recursion tree value: #{tree.class}"
  end
end

def oracle_vector_count(payload)
  payload.values.sum(&:size)
end

puts "[1/6] Checking that every Examples/*.lean is imported, required and listed in EXPECTED_PUBLIC_API..."
imported_examples = File.read(File.join(ROOT, "Examples.lean")).scan(/^import Examples\.(\w+)$/).flatten.sort
assert_eq(EXAMPLE_NAMES, imported_examples, "Examples.lean imports exactly the files under Examples/")
assert_eq(EXAMPLE_NAMES, EXPECTED_PUBLIC_API.keys.sort, "EXPECTED_PUBLIC_API has an entry for every Examples/*.lean")
EXAMPLE_NAMES.each do |name|
  assert_true(Object.const_defined?(name), "generated Ruby module #{name} is loaded")
  assert_true(File.exist?(File.join(VERIFIED_DIR, "#{snake_case(name)}.rb")), "generated file for #{name} exists")
end

puts "[2/6] Running the Lean oracle (native Lean, Core and RubySem must agree on each vector) and comparing the generated Ruby #{RUBY_VERSION}..."
fixed_oracle = run_oracle!
ORACLE_SECTIONS.each { |section| assert_true(!fixed_oracle.fetch(section).empty?, "fixed oracle has #{section} vectors") }
REQUIRED_ORACLE_KINDS.each do |section, kinds|
  missing = kinds - fixed_oracle.fetch(section).map { |c| c["kind"] }
  assert_true(missing.empty?, "fixed oracle produced no #{section} vectors of kind #{missing}")
end
verify_oracle_payload!(fixed_oracle, "fixed")
fixed_vector_count = oracle_vector_count(fixed_oracle)

puts "[2/6] Checking the generated string-predicate module against Ruby String operations..."
string_predicate_cases = [
  ["", "", true, true, true],
  ["Lean Ruby", "", true, true, true],
  ["Lean Ruby", "Lean", true, false, true],
  ["Lean Ruby", "Ruby", false, true, true],
  ["Lean Ruby", "Python", false, false, false],
  ["café🐈", "🐈", false, true, true],
  ["café🐈", "fé🐈", false, true, true]
]
string_predicate_cases.each_with_index do |(haystack, needle, starts, ends, includes), index|
  assert_eq(starts, call_verified(StringPredicates, :starts_with, haystack, needle), "string_predicates[#{index}].starts_with")
  assert_eq(ends, call_verified(StringPredicates, :ends_with, haystack, needle), "string_predicates[#{index}].ends_with")
  assert_eq(includes, call_verified(StringPredicates, :contains, haystack, needle), "string_predicates[#{index}].contains")
end
option_strings = [to_ruby_option("ruby"), to_ruby_option(nil), to_ruby_option("lean")]
assert_eq(true, call_verified(StringPredicates, :option_string_list_contains, option_strings, "lean"), "string_predicates.option_list_hit")
assert_eq(false, call_verified(StringPredicates, :option_string_list_contains, option_strings, "missing"), "string_predicates.option_list_miss")

puts "[3/6] Verifying proof/theorem erasure and the public API surface via `lean_ruby report`..."

def lean_to_snake(name)
  snake_case(name.split(".").last).to_sym
end

# Name of a lowered helper in the generated Ruby (`_impl_<this>` or a `_step_`/lambda variant).
def helper_ruby_fragment(lean_name)
  snake_case(lean_name.gsub(/[^A-Za-z0-9]+/, "_")).gsub(/_+/, "_").sub(/\A_/, "")
end

def parse_report_list!(report, label, lean_mod)
  match = report.match(/^#{Regexp.escape(label)} \((\d+)\):[ ]*(.*)$/)
  raise "lean_ruby report for #{lean_mod} has no '#{label} (N): ...' line; did the report format change?" unless match

  names = match[2].split(", ").map(&:strip).reject(&:empty?)
  assert_eq(match[1].to_i, names.size, "#{lean_mod} report '#{label}' count matches its list")
  names
end

# `lake exe` start-up dominates the report's run time, so the modules are reported concurrently.
reports = EXAMPLE_NAMES.map { |name| Thread.new { [name, run_report!("Examples.#{name}")] } }.map(&:value).to_h

EXPECTED_PUBLIC_API.each do |example_name, public_methods|
  mod = Object.const_get(example_name)
  lean_mod = "Examples.#{example_name}"
  report = reports.fetch(example_name)
  source = File.read(File.join(VERIFIED_DIR, "#{snake_case(example_name)}.rb"))

  exported = parse_report_list!(report, "Exported functions", lean_mod)
  assert_eq(public_methods.size, exported.size, "#{lean_mod}: exported function count equals EXPECTED_PUBLIC_API size")
  assert_eq(public_methods.sort, mod.public_instance_methods(false).sort, "#{mod} public methods match exported API exactly (no leaked helpers)")
  assert_eq([], parse_report_list!(report, "Uncertified theorems", lean_mod), "#{lean_mod} has no uncertified theorems")

  erased_theorems = parse_report_list!(report, "Erased theorems", lean_mod)
  header = source.lines.find { |line| line.start_with?("# Verified & erased theorems:") }
  if erased_theorems.empty?
    assert_true(header.nil?, "#{mod} has no erased-theorem header when Lean reports none")
  else
    assert_true(!header.nil?, "#{mod} has an erased-theorem header")
    assert_eq(erased_theorems.sort, header.delete_prefix("# Verified & erased theorems:").split(",").map(&:strip).sort,
              "#{mod} header lists exactly the theorems Lean reports as erased")
  end

  # A theorem must leave no trace in the generated code: not as a method (public or private) and not as any
  # identifier outside the header comment.
  code = source.lines.reject { |line| line.start_with?("# Verified & erased theorems:") }.join
  all_methods = mod.public_instance_methods(false) + mod.private_instance_methods(false) + mod.singleton_methods(false)
  erased_theorems.each do |theorem|
    short_name = theorem.split(".").last
    assert_true(!all_methods.include?(lean_to_snake(theorem)), "reported theorem #{theorem} is not a method of #{mod}")
    [short_name, lean_to_snake(theorem).to_s].uniq.each do |identifier|
      assert_true(!code.match?(/\b#{Regexp.escape(identifier)}\b/), "reported theorem #{theorem} does not appear as `#{identifier}` in the generated #{mod} code")
    end
  end

  parse_report_list!(report, "Lowered helpers", lean_mod).each do |helper|
    fragment = helper_ruby_fragment(helper)
    leaked = mod.public_instance_methods(false).select { |m| m.to_s.include?(fragment) }
    assert_eq([], leaked, "internal helper #{helper} must not be public on #{mod}")
  end
end

assert_true(reports.fetch("NestedStructs").include?("Examples.NestedStructs.PositiveQuantity"),
            "report lists PositiveQuantity as a Prop-invariant type not enforced at the Ruby boundary")
edge_cases_source = File.read(File.join(VERIFIED_DIR, "edge_cases.rb"))
assert_true(!edge_cases_source.include?(".eq_1"), "no internal eq_1 lemma in header")
assert_true(!edge_cases_source.include?("PropMid.h"), "no Prop-projection noise in theorem header")
assert_true(!(EdgeCases.public_instance_methods(false) + EdgeCases.private_instance_methods(false)).include?(:h), "the Prop field `h` of PropMid is not a method")
assert_true(!PaidLeave.respond_to?(:_guard_leave_policy!), "ADT guard helper stays private")
assert_true(!Authorization.respond_to?(:examples_authorization_authorize_lam_0), "lambda helper stays private")

puts "[4/6] Verifying hardened runtime, adversarial inputs and regression Examples..."

NAT_MESSAGE = /must be a non-negative Integer \(Lean Nat\)/
NEGATIVE_NAT_MESSAGE = /must be a non-negative Integer \(Lean Nat\), got a negative Integer/
INT_MESSAGE = /must be an Integer \(Lean Int\)/
STRING_MESSAGE = /must be a valid UTF-8 String \(Lean String\)/

assert_raises(ArgumentError, "negative total Nat", match: /\Atotal #{NEGATIVE_NAT_MESSAGE}/) { PaidLeave.remaining_leave(-1, 2) }
assert_raises(ArgumentError, "negative used Nat", match: /\Aused #{NEGATIVE_NAT_MESSAGE}/) { PaidLeave.remaining_leave(10, -3) }
assert_raises(ArgumentError, "float Nat", match: /\Atotal #{NAT_MESSAGE}, got #<Float>/) { PaidLeave.remaining_leave(10.5, 2) }
assert_raises(ArgumentError, "string Nat", match: /\Atotal #{NAT_MESSAGE}, got #<String bytesize=2>/) { PaidLeave.remaining_leave("10", 2) }
assert_raises(ArgumentError, "negative element in Nat list", match: /\Axs\[1\] #{NEGATIVE_NAT_MESSAGE}/) { ListAndOption.sum_list([1, -2, 3]) }
assert_raises(ArgumentError, "non-array for List", match: /\Axs must be an Array \(Lean List\), got #<String bytesize=3>/) { ListAndOption.sum_list("123") }
assert_raises(ArgumentError, "non-Option for Option", match: /\Ax must be LeanRuntime::Option::None or ::Some, got #<Integer>/) { ListAndOption.option_add(42, 1) }
assert_raises(ArgumentError, "negative value inside Option::Some Nat", match: /\Ax\.value #{NEGATIVE_NAT_MESSAGE}/) do
  ListAndOption.option_add(LeanRuntime::Option::Some.new(value: -3), 1)
end
assert_raises(ArgumentError, "non-Bool for Bool", match: /\Ais_vip must be a Boolean \(Lean Bool\), got #<String bytesize=4>/) { ListAndOption.greet_user("alice", "true") }
assert_raises(ArgumentError, "non-String for String", match: /\Aname #{STRING_MESSAGE}, got #<Integer>/) { ListAndOption.greet_user(123, true) }
assert_raises(ArgumentError, "float Int", match: /\Aa #{INT_MESSAGE}, got #<Float>/) { ListAndOption.int_div_mod_sum(7.5, 2) }
assert_raises(ArgumentError, "negative max_carryover in LeavePolicy", match: /\Apolicy\.max_carryover #{NEGATIVE_NAT_MESSAGE}/) do
  PaidLeave.carryover_days(5, PaidLeave::LeavePolicy.new(-1, 6, false))
end
assert_raises(ArgumentError, "wrong LeavePolicy type", match: /\Apolicy must be LeavePolicy, got #<Hash>/) do
  PaidLeave.evaluate_leave_request(10, 0, 1, 12, { max_carryover: 5 })
end
assert_raises(ArgumentError, "negative base_monthly in PayrollInput", match: /\Ainp\.base_monthly #{NEGATIVE_NAT_MESSAGE}/) do
  Payroll.calculate_pay_slip(Payroll::PayrollInput.new(Payroll::EmploymentType::FullTime.new, -1000, 0, 0, 20, 0))
end
assert_raises(ArgumentError, "negative hourly_rate in nested EmploymentType::PartTime", match: /\Ainp\.emp_type\.hourly_rate #{NEGATIVE_NAT_MESSAGE}/) do
  Payroll.calculate_pay_slip(Payroll::PayrollInput.new(Payroll::EmploymentType::PartTime.new(-500), 1000, 0, 0, 20, 0))
end
assert_raises(ArgumentError, "negative approval amount in nested Action::Approve", match: /\Aaction\.amount #{NEGATIVE_NAT_MESSAGE}/) do
  Authorization.authorize(
    Authorization::Role::Admin.new,
    Authorization::Action::Approve.new(-10),
    Authorization::Resource.new("hr", false, 100)
  )
end
assert_raises(ArgumentError, "non-String department in Role::Manager", match: /\Arole\.department #{STRING_MESSAGE}, got #<Integer>/) do
  Authorization.authorize(
    Authorization::Role::Manager.new(7),
    Authorization::Action::Read.new,
    Authorization::Resource.new("hr", false, 100)
  )
end
[["HR", "hr"], [" hr ", "hr"], ["hr", "HR"], ["hr", "hr "]].each do |role_department, resource_department|
  label = "department #{role_department.inspect} vs #{resource_department.inspect}"
  resource = Authorization::Resource.new(resource_department, false, 100)
  assert_eq(false, call_verified(Authorization, :authorize, Authorization::Role::Manager.new(role_department), Authorization::Action::Read.new, resource), "unnormalized #{label}: manager read")
  assert_eq(false, call_verified(Authorization, :authorize, Authorization::Role::Member.new(role_department), Authorization::Action::Read.new, resource), "unnormalized #{label}: member read")
  assert_eq(false, call_verified(Authorization, :supervises, Authorization::Role::Manager.new(role_department), Authorization::Role::Member.new(resource_department)), "unnormalized #{label}: supervises")
end
assert_eq(true, call_verified(Authorization, :authorize, Authorization::Role::Manager.new("hr"), Authorization::Action::Read.new, Authorization::Resource.new("hr", false, 100)), "identical departments match")
assert_raises(ArgumentError, "non-Role supervisor", match: /\Asupervisor must be Role, got #<Symbol>/) do
  Authorization.supervises(:admin, Authorization::Role::Admin.new)
end
assert_raises(ArgumentError, "negative employee_id in LeaveParty", match: /\Aactor\.employee_id #{NEGATIVE_NAT_MESSAGE}/) do
  Authorization.authorize_leave(
    Authorization::LeaveParty.new(-1, Authorization::Role::Admin.new),
    Authorization::LeaveAction::View.new,
    Authorization::LeaveParty.new(1, Authorization::Role::Admin.new)
  )
end
assert_raises(ArgumentError, "non-LeaveAction action", match: /\Aaction must be LeaveAction, got #<Symbol>/) do
  Authorization.authorize_leave(
    Authorization::LeaveParty.new(1, Authorization::Role::Admin.new), :view,
    Authorization::LeaveParty.new(1, Authorization::Role::Admin.new)
  )
end
assert_raises(ArgumentError, "Prod non-Prod", match: /\Ap must be LeanRuntime::Prod, got #<String bytesize=3>/) { EdgeCases.swap_pair("bad") }
assert_raises(ArgumentError, "Prod invalid fst", match: /\Ap\.fst #{NEGATIVE_NAT_MESSAGE}/) { EdgeCases.swap_pair(LeanRuntime::Prod.new(-1, "ok")) }
assert_raises(ArgumentError, "Prod invalid snd", match: /\Ap\.snd #{STRING_MESSAGE}, got #<Integer>/) { EdgeCases.swap_pair(LeanRuntime::Prod.new(1, 123)) }

# Lean field names that collide after snake_casing (`fooBar`/`foo_bar`) or with the methods `case ... in` calls
# (`deconstruct`, `deconstruct_keys`) must still map to distinct Data members, in declaration order.
[
  [EdgeCases::NamedFields, :increment_named_fields],
  [EdgeCases::NamedVariant::Values, :increment_named_variant]
].each do |klass, method|
  input = [7, "label", true, -11]
  result = call_verified(EdgeCases, method, klass.new(*input))
  positional = case result
               in [*fields]
                 fields
               end
  assert_eq([8, "label", true, -11], positional, "#{method} preserves positional fields")
  keyed = case result
          in { foo_bar:, foo_bar_2:, deconstruct_field:, deconstruct_keys_field: }
            [foo_bar, foo_bar_2, deconstruct_field, deconstruct_keys_field]
          end
  assert_eq(positional, keyed, "#{method} preserves named fields")

  [[:foo_bar, -1], [:foo_bar_2, 0], [:deconstruct_field, 0], [:deconstruct_keys_field, "bad"]].each_with_index do |(field, invalid), index|
    args = input.dup
    args[index] = invalid
    assert_raises(ArgumentError, "#{method} guards #{field}", match: /\.#{field} must be/) do
      call_verified(EdgeCases, method, klass.new(*args))
    end
  end
end
assert_raises(ArgumentError, "negative accumulator", match: /\Aacc #{NEGATIVE_NAT_MESSAGE}/) { EdgeCases.sum_list_tr([1], -1) }

# Data subclasses that spoof accessors / deconstruct must be rejected (exact class check on the value).
spoofed_policy_class = Class.new(PaidLeave::LeavePolicy) do
  def deconstruct = [999, 0, true]
end
assert_raises(ArgumentError, "subclass of LeavePolicy rejected", match: /\Apolicy must be LeavePolicy, got #<anonymous class>/) do
  PaidLeave.carryover_days(100, spoofed_policy_class.new(1, 0, false))
end

spoofed_resource_class = Class.new(Authorization::Resource) do
  def deconstruct = ["hr", false, 1000]
end
assert_raises(ArgumentError, "subclass of Resource rejected", match: /\Ares must be Resource, got #<anonymous class>/) do
  Authorization.authorize(Authorization::Role::Admin.new, Authorization::Action::Approve.new(1), spoofed_resource_class.new("hr", true, 1000))
end

spoofed_array_class = Class.new(Array) do
  def each_with_index
    yield(-5, 0) if block_given?
  end
end
assert_raises(ArgumentError, "Array subclass rejected", match: /\Axs must be an Array \(Lean List\), got #<anonymous class>/) do
  ListAndOption.sum_list(spoofed_array_class.new([1, 2]))
end

# Objects that lie about is_a? / == / inspect must be rejected with ArgumentError (never accepted, never NoMethodError).
spoofed_integer = Class.new do
  def is_a?(klass) = true
  def >=(other) = true
  def +(other) = 42
  def inspect = "SPOOFED_INSPECT"
end.new
spoofed_integer_error = assert_raises(ArgumentError, "object overriding is_a? rejected as Nat", match: /\Atotal #{NAT_MESSAGE}, got #<anonymous class>/) do
  PaidLeave.remaining_leave(spoofed_integer, 0)
end
assert_true(!spoofed_integer_error.message.include?("SPOOFED_INSPECT"), "boundary error does not call the value's inspect")
assert_raises(ArgumentError, "BasicObject rejected as ArgumentError", match: /\Atotal #{NAT_MESSAGE}, got #<BasicObject>/) { PaidLeave.remaining_leave(BasicObject.new, 0) }
spoofed_bool = Class.new do
  def ==(other) = true
  def inspect = "SPOOFED_INSPECT"
end.new
assert_raises(ArgumentError, "object overriding == rejected as Bool", match: /\Ais_vip must be a Boolean/) { ListAndOption.greet_user("alice", spoofed_bool) }

# String subclasses, invalid UTF-8, binary and US-ASCII strings are rejected.
assert_raises(ArgumentError, "String subclass rejected", match: /\Aname #{STRING_MESSAGE}, got #<anonymous class>/) do
  ListAndOption.greet_user(Class.new(String).new("bob"), true)
end
assert_raises(ArgumentError, "invalid UTF-8 rejected", match: /\Aname #{STRING_MESSAGE}, got #<String bytesize=2>/) do
  ListAndOption.greet_user("\xFF\xFE".dup.force_encoding(Encoding::UTF_8), true)
end
assert_raises(ArgumentError, "ASCII-8BIT rejected", match: /\Aname #{STRING_MESSAGE}, got #<String bytesize=5>/) { ListAndOption.greet_user("alice".b, true) }
assert_raises(ArgumentError, "US-ASCII rejected", match: /\Aname #{STRING_MESSAGE}, got #<String bytesize=1>/) { ListAndOption.greet_user("a".encode(Encoding::US_ASCII), true) }

# The size limit is on UTF-8 bytes, not characters: 4-byte emoji reach it with a quarter of the characters.
max_input_size = LeanRuntime::MAX_INPUT_SIZE
emoji_at_limit = "😀" * (max_input_size / 4)
assert_eq(max_input_size / 4, call_verified(ListAndOption, :string_length, emoji_at_limit), "string of exactly MAX_INPUT_SIZE bytes is accepted")
assert_raises(ArgumentError, "one byte over MAX_INPUT_SIZE rejected although the character count is far below it", match: /\As exceeds MAX_INPUT_SIZE \(#{max_input_size} bytes\)/) do
  ListAndOption.string_length("#{emoji_at_limit}a")
end
assert_raises(ArgumentError, "ASCII string over MAX_INPUT_SIZE rejected", match: /\Aname exceeds MAX_INPUT_SIZE/) do
  ListAndOption.greet_user("a" * (max_input_size + 1), true)
end

# A huge rejected value must not be copied into the error message (reflection DoS / log flooding).
giant_error = assert_raises(ArgumentError, "giant negative integer rejected", match: NEGATIVE_NAT_MESSAGE) { PaidLeave.remaining_leave(-(10**200_000), 0) }
assert_true(giant_error.message.length < 300, "giant negative integer error message stays short (len=#{giant_error.message.length})")

# Non-tail recursion is linear and rescuable; tail recursion keeps constant stack.
assert_eq(2_001_000, ListAndOption.sum_list((1..2_000).to_a), "sum_list on 2k elements")
assert_eq(5_000_050_000, EdgeCases.sum_list_tr((1..100_000).to_a, 0), "sum_list_tr on 100k elements runs as a loop")

# --- LeanRuntime: describe_input never reveals the input --------------------------------------------
secret = "secret-token-1234"
assert_eq("#<String bytesize=#{secret.bytesize}>", LeanRuntime.describe_input(secret), "describe_input(String) shows only the size")
assert_eq("#<Array size=2>", LeanRuntime.describe_input([secret, secret]), "describe_input(Array) shows only the size")
assert_eq("#<Hash>", LeanRuntime.describe_input({ token: secret }), "describe_input(Hash) shows only the class")
assert_eq("#<anonymous class>", LeanRuntime.describe_input(Class.new { def inspect = secret }.new), "describe_input does not call a user-defined inspect")
assert_eq("#<BasicObject>", LeanRuntime.describe_input(BasicObject.new), "describe_input accepts BasicObject")
[-123_456_789, 123_456.5, secret, [secret], { secret => secret }, :"#{secret}"].each do |value|
  error = assert_raises(ArgumentError, "nat! rejects #{value.class}", match: NAT_MESSAGE) { LeanRuntime.nat!(value, "n") }
  assert_true(!error.message.include?("123456") && !error.message.include?(secret), "nat! error for #{value.class} does not contain the input")
end

# --- LeanRuntime: Nat ^ and << limits -------------------------------------------------------------
max_nat_bits = LeanRuntime::MAX_NAT_BITS
assert_true(LeanRuntime::NatLimitError < ArgumentError, "NatLimitError is an ArgumentError")
assert_eq(max_nat_bits, LeanRuntime.nat_pow(2, max_nat_bits - 1).bit_length, "nat_pow accepts a result of exactly MAX_NAT_BITS bits")
assert_raises(LeanRuntime::NatLimitError, "nat_pow rejects a result above MAX_NAT_BITS bits", match: /MAX_NAT_BITS/) { LeanRuntime.nat_pow(2, max_nat_bits) }
assert_raises(LeanRuntime::NatLimitError, "nat_pow rejects exponent 2**64", match: /MAX_NAT_BITS/) { LeanRuntime.nat_pow(2, 2**64) }
assert_raises(LeanRuntime::NatLimitError, "nat_pow rejects 10**(10**9)", match: /MAX_NAT_BITS/) { LeanRuntime.nat_pow(10, 10**9) }
assert_eq(1, LeanRuntime.nat_pow(1, 2**64), "nat_pow(1, huge) is 1 without computing")
assert_eq(0, LeanRuntime.nat_pow(0, 2**64), "nat_pow(0, huge) is 0 without computing")
assert_eq(1, LeanRuntime.nat_pow(7, 0), "nat_pow(x, 0) is 1")
assert_eq(max_nat_bits, LeanRuntime.nat_shl(1, max_nat_bits - 1).bit_length, "nat_shl accepts a result of exactly MAX_NAT_BITS bits")
assert_raises(LeanRuntime::NatLimitError, "nat_shl rejects a result above MAX_NAT_BITS bits", match: /MAX_NAT_BITS/) { LeanRuntime.nat_shl(1, max_nat_bits) }
assert_raises(LeanRuntime::NatLimitError, "nat_shl(1, 2**64) raises NatLimitError, not NoMemoryError", match: /MAX_NAT_BITS/) { LeanRuntime.nat_shl(1, 2**64) }
assert_eq(0, LeanRuntime.nat_shl(0, 2**64), "nat_shl(0, huge) is 0 without computing")
assert_raises(LeanRuntime::NatLimitError, "generated big_pow rejects exponent 2**64", match: /MAX_NAT_BITS/) { NameCollisions.big_pow(2, 2**64) }
assert_raises(LeanRuntime::NatLimitError, "generated big_shl rejects shift 2**64", match: /MAX_NAT_BITS/) { NameCollisions.big_shl(1, 2**64) }
# (bit_length - 1) * exponent is 2**24 - 1 here, so the early check passes while the exact result has 2**24 + 1 bits.
assert_raises(LeanRuntime::NatLimitError, "generated big_pow rejects a result just past MAX_NAT_BITS", match: /MAX_NAT_BITS/) { NameCollisions.big_pow(3 << 5_592_404, 3) }
assert_raises(ArgumentError, "NatLimitError is rescuable as ArgumentError at the Rails boundary", match: /MAX_NAT_BITS/) { NameCollisions.big_pow(10, 10**9) }

# --- LeanRuntime: version mismatch is rejected instead of silently reusing a foreign runtime --------
def run_ruby(code)
  Open3.capture3(RbConfig.ruby, "-w", "-e", code)
end

runtime_path = File.join(VERIFIED_DIR, "lean_runtime.rb")
generated_path = File.join(VERIFIED_DIR, "paid_leave.rb")
[
  ["older RUNTIME_VERSION", "module LeanRuntime; RUNTIME_VERSION = #{LeanRuntime::RUNTIME_VERSION - 1}; end"],
  ["newer RUNTIME_VERSION", "module LeanRuntime; RUNTIME_VERSION = #{LeanRuntime::RUNTIME_VERSION + 1}; end"],
  ["missing RUNTIME_VERSION", "module LeanRuntime; end"]
].each do |description, preloaded_runtime|
  [runtime_path, generated_path].each do |file|
    _, err, status = run_ruby("#{preloaded_runtime}; require #{file.dump}")
    assert_true(!status.success?, "#{File.basename(file)} refuses a preloaded runtime with #{description}")
    assert_true(err.include?("incompatible LeanRuntime"), "#{File.basename(file)} names the incompatible runtime (#{description}): #{err.lines.first}")
  end
end
_, err, status = run_ruby("module LeanRuntime; RUNTIME_VERSION = #{LeanRuntime::RUNTIME_VERSION}; end; require #{runtime_path.dump}; puts 1")
assert_true(status.success? && err.empty?, "a preloaded runtime of the same version is accepted without warnings (#{err})")

# --- Examples.Recursion ---------------------------------------------------------------------------
deep_recursion_depth = 100_000
assert_eq(LeanRuntime::Option::Some.new(value: deep_recursion_depth),
          call_verified(Recursion, :opt_loop, deep_recursion_depth, LeanRuntime::Option::None.new),
          "opt_loop (join point calling back into the loop) runs #{deep_recursion_depth} iterations without stack growth")
assert_eq(true, call_verified(Recursion, :is_even, deep_recursion_depth), "mutual recursion is_even #{deep_recursion_depth}")
assert_eq(false, call_verified(Recursion, :is_odd, deep_recursion_depth), "mutual recursion is_odd #{deep_recursion_depth}")
assert_eq(false, call_verified(Recursion, :is_even, deep_recursion_depth + 1), "mutual recursion is_even #{deep_recursion_depth + 1}")
assert_eq(6, call_verified(Recursion, :sum_list, [1, 2, 3]), "Recursion.sum_list on a short list")
assert_raises(LeanRuntime::StackDepthError, "non-tail sum_list on #{deep_recursion_depth} elements", match: /`sum_list` exceeded the Ruby stack depth/) do
  Recursion.sum_list((1..deep_recursion_depth).to_a)
end
assert_true(LeanRuntime::StackDepthError < StandardError && !(LeanRuntime::StackDepthError < SystemStackError), "StackDepthError is a rescuable StandardError")

leaf_one = Recursion::Tree::Leaf.new(1)
assert_eq(3, call_verified(Recursion, :tree_sum, Recursion::Tree::Node.new(leaf_one, Recursion::Tree::Leaf.new(2))), "tree_sum on a small tree")
assert_eq(3, call_verified(Recursion, :sum, Recursion::Tree::Node.new(leaf_one, Recursion::Tree::Leaf.new(2))), "Tree.sum on a small tree")
assert_eq(1_001, call_verified(Recursion, :tree_sum, call_verified(Recursion, :left_spine, 1_000, leaf_one)), "left_spine(1000) then tree_sum")
assert_raises(LeanRuntime::StackDepthError, "tree_sum on a #{deep_recursion_depth}-deep tree", match: /exceeded the Ruby stack depth/) do
  Recursion.tree_sum(Recursion.left_spine(deep_recursion_depth, leaf_one))
end

# Guards of recursive types walk the input with an explicit stack, so depth is limited by the heap and not
# by the Ruby VM stack. Data#==, #inspect and #hash recurse in C and overflow on a deep value, so deep
# results are compared by an iterative walk that also requires a frozen copy sharing no node with the input.
def deep_frozen_copy_of?(original, copy)
  pending = [[original, copy]]
  until pending.empty?
    original_node, copy_node = pending.pop
    if original_node.instance_of?(String)
      # A frozen input String may be returned as is; a mutable one must come back as a frozen copy.
      return false unless copy_node.instance_of?(String) && original_node == copy_node && copy_node.frozen?
      return false if !original_node.frozen? && original_node.equal?(copy_node)
    elsif original_node.is_a?(Data) || original_node.is_a?(Array)
      original_children = original_node.is_a?(Data) ? original_node.deconstruct : original_node
      copy_children = copy_node.is_a?(Data) ? copy_node.deconstruct : copy_node
      # Every Array is rebuilt (even an empty one, which the caller could still mutate); only a field-less
      # Data (Option::None) has no content to share, and the guard returns it as is.
      must_be_private_copy = original_node.is_a?(Array) || !original_children.empty?
      return false if original_node.class != copy_node.class || (must_be_private_copy && (original_node.equal?(copy_node) || !copy_node.frozen?))
      return false if original_children.size != copy_children.size

      pending.concat(original_children.zip(copy_children))
    elsif original_node != copy_node
      return false
    end
  end
  true
end

def left_spine_length(tree)
  length = 0
  while tree.is_a?(Recursion::Tree::Node)
    length += 1
    tree = tree.field_0
  end
  length
end

# Hostile-input variants use a depth that is still several times the Ruby stack limit but keeps the suite fast.
hostile_depth = 20_000
deep_left_tree = (1..deep_recursion_depth).reduce(leaf_one) { |tree, _| Recursion::Tree::Node.new(tree, leaf_one) }
deep_right_tree = (1..deep_recursion_depth).reduce(leaf_one) { |tree, _| Recursion::Tree::Node.new(leaf_one, tree) }
[["left", deep_left_tree], ["right", deep_right_tree]].each do |side, deep_tree|
  echoed = call_verified(Recursion, :left_spine, 0, deep_tree)
  assert_true(deep_frozen_copy_of?(deep_tree, echoed), "a #{deep_recursion_depth}-deep #{side} tree passes the boundary guard as a frozen deep copy")
end
assert_eq(deep_recursion_depth + 5, left_spine_length(call_verified(Recursion, :left_spine, 5, deep_left_tree)),
          "left_spine on a #{deep_recursion_depth}-deep tree extends it")
reversible_list = (1..deep_recursion_depth).to_a
assert_eq(reversible_list.reverse + [0], call_verified(Recursion, :rev_onto, reversible_list, [0]), "rev_onto on a #{deep_recursion_depth}-element list")
assert_true(!reversible_list.frozen? && reversible_list == (1..deep_recursion_depth).to_a, "a #{deep_recursion_depth}-element list argument is neither frozen nor changed")

assert_raises(ArgumentError, "bad leaf at the bottom of a #{hostile_depth}-deep tree",
              match: /\At(\.field_0){16}\.\.\.\(\d+ more\)\.\.\.(\.field_0)+ #{NEGATIVE_NAT_MESSAGE}/) do
  Recursion.left_spine(0, (1..hostile_depth).reduce(Recursion::Tree::Leaf.new(-1)) { |tree, _| Recursion::Tree::Node.new(tree, leaf_one) })
end
foreign_in_second_field = Recursion::Tree::Node.new((1..hostile_depth / 2).reduce(leaf_one) { |tree, _| Recursion::Tree::Node.new(tree, leaf_one) }, :oops)
assert_raises(ArgumentError, "foreign value after a deep first field",
              match: /\At(\.field_0){16}\.\.\.\(\d+ more\)\.\.\.(\.field_0)*\.field_1 must be Tree, got #<Symbol>\z/) do
  Recursion.left_spine(0, (1..hostile_depth / 2).reduce(foreign_in_second_field) { |tree, _| Recursion::Tree::Node.new(tree, leaf_one) })
end
assert_raises(ArgumentError, "bad leaf in the second field of a tree", match: /\At\.field_1\.field_0 #{NEGATIVE_NAT_MESSAGE}/) do
  Recursion.left_spine(0, Recursion::Tree::Node.new(leaf_one, Recursion::Tree::Leaf.new(-2)))
end
assert_raises(ArgumentError, "root of the wrong class", match: /\At must be Tree, got #<Hash>/) { Recursion.left_spine(0, {}) }

# The generated programs have no recursive type through an Array, so the Array cases use schemas written by
# hand for the same runtime entry point.
rose_class = Data.define(:weight, :children)
forest_class = Data.define(:entries)
even_class = Data.define(:next_link)
odd_class = Data.define(:next_link)
ctor_shape = ->(klass, names, types) { LeanRuntime::CtorShape.new(klass, names, types) }
adt_shape = ->(name, ctors) { LeanRuntime::AdtShape.new(name, ctors) }
hand_schema = {
  Rose: adt_shape.call("Rose", [ctor_shape.call(rose_class, %w[weight children], [:nat, [:list, [:adt, :Rose]]])]),
  Forest: adt_shape.call("Forest", [ctor_shape.call(forest_class, %w[entries], [[:list, [:prod, :str, [:option, [:adt, :Forest]]]]])]),
  Even: adt_shape.call("Even", [ctor_shape.call(even_class, %w[next_link], [[:option, [:adt, :Odd]]])]),
  Odd: adt_shape.call("Odd", [ctor_shape.call(odd_class, %w[next_link], [[:option, [:adt, :Even]]])])
}.freeze
guard_hand_schema = ->(value, key) { LeanRuntime.guard_adt!(value, hand_schema, key, "input") }

deep_rose = (1..hostile_depth).reduce(rose_class.new(0, [])) { |rose, depth| rose_class.new(depth, [rose]) }
guarded_rose = guard_hand_schema.call(deep_rose, :Rose)
assert_true(deep_frozen_copy_of?(deep_rose, guarded_rose), "a #{hostile_depth}-deep rose tree (recursion through List) is rebuilt as a frozen deep copy")
assert_true(!deep_rose.children.frozen?, "the rose tree argument keeps its mutable Arrays")
shared_rose = rose_class.new(2, [])
shared_children = [shared_rose]
sharing_rose = rose_class.new(1, [shared_rose, shared_rose, rose_class.new(3, shared_children), rose_class.new(4, shared_children)])
assert_true(deep_frozen_copy_of?(sharing_rose, guard_hand_schema.call(sharing_rose, :Rose)), "a subtree or an Array shared by two parents is not a cycle")

cyclic_children = []
cyclic_rose = rose_class.new(1, cyclic_children)
cyclic_children << cyclic_rose
circular_error = assert_raises(LeanRuntime::CircularInputError, "an Array that contains itself through a Data", match: /\Ainput\.children\[0\]\.children contains itself/) do
  Timeout.timeout(10) { guard_hand_schema.call(cyclic_rose, :Rose) }
end
assert_true(circular_error.is_a?(ArgumentError), "CircularInputError is an ArgumentError, like every other boundary error")
assert_raises(ArgumentError, "a Hash where a rose tree is expected", match: /\Ainput\.children\[0\] must be Rose, got #<Hash>/) do
  guard_hand_schema.call(rose_class.new(1, [{}]), :Rose)
end

forest = forest_class.new([LeanRuntime::Prod.new("a", LeanRuntime::Option::None.new),
                           LeanRuntime::Prod.new("b", LeanRuntime::Option::Some.new(value: forest_class.new([])))])
assert_true(deep_frozen_copy_of?(forest, guard_hand_schema.call(forest, :Forest)), "a recursive type through List, Prod and Option is rebuilt as a frozen deep copy")
assert_raises(ArgumentError, "a bad String deep inside List, Prod and Option", match: /\Ainput\.entries\[1\]\.snd\.value\.entries\[0\]\.fst #{STRING_MESSAGE}/) do
  inner_forest = forest_class.new([LeanRuntime::Prod.new(1, LeanRuntime::Option::None.new)])
  guard_hand_schema.call(forest_class.new([LeanRuntime::Prod.new("a", LeanRuntime::Option::None.new),
                                           LeanRuntime::Prod.new("b", LeanRuntime::Option::Some.new(value: inner_forest))]), :Forest)
end

mutual_chain = (1..hostile_depth).reduce(even_class.new(LeanRuntime::Option::None.new)) do |inner, depth|
  (depth.odd? ? odd_class : even_class).new(LeanRuntime::Option::Some.new(value: inner))
end
mutual_chain_key = hostile_depth.odd? ? :Odd : :Even
assert_true(deep_frozen_copy_of?(mutual_chain, guard_hand_schema.call(mutual_chain, mutual_chain_key)), "a #{hostile_depth}-deep chain of two mutually recursive types is rebuilt as a frozen deep copy")
assert_raises(ArgumentError, "a mutually recursive type of the wrong kind", match: /\Ainput\.next_link\.value must be Odd, got #<anonymous class>/) do
  guard_hand_schema.call(even_class.new(LeanRuntime::Option::Some.new(value: even_class.new(LeanRuntime::Option::None.new))), :Even)
end

# The explicit-stack walk overwrites the Array returned by Data#deconstruct with the canonical fields.
assert_true(!LeanRuntime::DATA_DECONSTRUCT.bind_call(leaf_one).equal?(LeanRuntime::DATA_DECONSTRUCT.bind_call(leaf_one)),
            "Data#deconstruct returns a fresh Array, so that does not change the guarded value")
# It checks classes through `bind_call`, so a value cannot claim a class it lacks.
claims_to_be_leaf = Object.new
def claims_to_be_leaf.instance_of?(_klass) = true
def claims_to_be_leaf.deconstruct = [1]
[["an object claiming to be a Tree::Leaf", claims_to_be_leaf, /got #<Object>\z/],
 ["a subclass of Tree::Leaf", Class.new(Recursion::Tree::Leaf).new(1), /got #<anonymous class>\z/]].each do |description, impostor, message|
  assert_raises(ArgumentError, "#{description} at the bottom of a #{hostile_depth}-deep tree", match: /must be Tree, #{message}/) do
    Recursion.left_spine(0, (1..hostile_depth).reduce(impostor) { |tree, _| Recursion::Tree::Node.new(tree, leaf_one) })
  end
end

# Self-referencing containers passed where a tree or a list of Nats is expected are rejected at once.
cyclic_hash = {}
cyclic_hash[:self] = cyclic_hash
self_containing_array = []
self_containing_array << self_containing_array
[["a Hash containing itself", cyclic_hash, /\At must be Tree, got #<Hash>\z/],
 ["an Array containing itself", self_containing_array, /\At must be Tree, got #<Array size=1>\z/]].each do |description, hostile, message|
  assert_raises(ArgumentError, "#{description} where a tree is expected", match: message) do
    Timeout.timeout(10) { Recursion.left_spine(0, hostile) }
  end
end
assert_raises(ArgumentError, "an Array containing itself in a List of Nat", match: /\Axs\[0\] #{NAT_MESSAGE}, got #<Array size=1>\z/) do
  Timeout.timeout(10) { Recursion.sum_list(self_containing_array) }
end

# The generated glue of the guards of recursive types (the Ruby-recursive guard that gives up on deep input,
# and the fallback to the explicit-stack walk) on shapes no Example has: recursion through List, mutual
# recursion through Option, recursion through List and Prod, and a plain structure inside a recursive type.
Dir.mktmpdir do |dir|
  fixture_path = File.join(dir, "RecursiveGuards.lean")
  File.write(fixture_path, <<~LEAN)
    namespace RecursiveGuards

    inductive Rose where
      | node (weight : Nat) (children : List Rose)

    mutual
      inductive Block where
        | stmt (name : String) (body : Option Block2)
      inductive Block2 where
        | wrap (inner : Block) (count : Nat)
    end

    structure Meta where
      tag : String
      size : Nat

    inductive Doc where
      | text (info : Meta) (pairs : List (Nat × Doc))
      | empty

    def idRose (r : Rose) : Rose := r

    def rootWeight (r : Rose) : Nat :=
      match r with
      | .node w _ => w

    def idBlock (b : Block) : Block := b

    def idDoc (d : Doc) : Doc := d

    end RecursiveGuards
  LEAN
  env = elan_env.merge("LEAN_PATH" => [dir, ENV["LEAN_PATH"]].compact.join(File::PATH_SEPARATOR))
  out, err, status = Open3.capture3(env, "lake", "env", "lean", "-R", dir, "-o", File.join(dir, "RecursiveGuards.olean"), fixture_path, chdir: ROOT)
  assert_true(status.success?, "compile recursive guard fixture (#{out}#{err})")
  generated = File.join(dir, "recursive_guards.rb")
  _, err, status = Open3.capture3(
    env, "lake", "exe", "lean_ruby", "transpile", "--module", "RecursiveGuards", "--ruby-module", "RecursiveFixture",
    "--standalone", "--out", generated, chdir: ROOT
  )
  assert_true(status.success?, "transpile recursive guard fixture (#{err})")
  require generated

  rose_node = RecursiveFixture::Rose::Node
  shallow_rose = rose_node.new(7, [rose_node.new(1, []), rose_node.new(2, [rose_node.new(3, [])])])
  assert_true(deep_frozen_copy_of?(shallow_rose, RecursiveFixture.id_rose(shallow_rose)), "a shallow rose tree is rebuilt as a frozen deep copy")
  assert_eq(7, RecursiveFixture.root_weight(shallow_rose), "root_weight of a shallow rose tree")

  # Depth 100 stays in the Ruby-recursive guard; 101 and above use the explicit-stack walk.
  [100, 101, 300, deep_recursion_depth].each do |depth|
    nested = (1..depth).reduce(rose_node.new(0, [])) { |rose, weight| rose_node.new(weight, [rose]) }
    assert_true(deep_frozen_copy_of?(nested, RecursiveFixture.id_rose(nested)), "a #{depth}-deep rose tree is rebuilt as a frozen deep copy")
    assert_eq(depth, RecursiveFixture.root_weight(nested), "root_weight of a #{depth}-deep rose tree")
    assert_true(!nested.children.frozen?, "the #{depth}-deep rose tree argument keeps its mutable Arrays")

    # The message of the Ruby-recursive guard lists the whole path; the explicit-stack walk elides its middle.
    rose_path = /(\.children\[0\]|\.\.\.\(\d+ more\)\.\.\.|\[0\])+/
    error_depth = [depth, hostile_depth].min
    bad_leaf = (1..error_depth).reduce(rose_node.new(-3, [])) { |rose, _| rose_node.new(1, [rose]) }
    error = assert_raises(ArgumentError, "negative weight at the bottom of a #{error_depth}-deep rose tree", match: /\Ar#{rose_path}\.weight #{NEGATIVE_NAT_MESSAGE}/) do
      RecursiveFixture.id_rose(bad_leaf)
    end
    uses_explicit_stack = error_depth > 100
    assert_eq(uses_explicit_stack, error.message.include?(" more)..."), "the #{error_depth}-deep rose tree error comes from the #{uses_explicit_stack ? "explicit-stack walk" : "Ruby-recursive guard"}")
    assert_raises(ArgumentError, "Hash at the bottom of a #{error_depth}-deep rose tree", match: /\Ar#{rose_path} must be Rose, got #<Hash>\z/) do
      RecursiveFixture.id_rose((1..error_depth).reduce(rose_node.new(1, [{}])) { |rose, _| rose_node.new(1, [rose]) })
    end
    assert_raises(ArgumentError, "an object claiming to be a Rose::Node at the bottom of a #{error_depth}-deep rose tree", match: /\Ar#{rose_path} must be Rose, got #<Object>\z/) do
      RecursiveFixture.id_rose((1..error_depth).reduce(rose_node.new(1, [claims_to_be_leaf])) { |rose, _| rose_node.new(1, [rose]) })
    end
  end

  [3, hostile_depth].each do |depth|
    cyclic_children = []
    cyclic_node = rose_node.new(1, cyclic_children)
    cyclic_children << cyclic_node
    wrapped_cycle = (1..depth).reduce(cyclic_node) { |rose, _| rose_node.new(1, [rose]) }
    assert_raises(LeanRuntime::CircularInputError, "an Array containing itself below #{depth} rose nodes", match: /contains itself/) do
      Timeout.timeout(20) { RecursiveFixture.id_rose(wrapped_cycle) }
    end
  end

  block_stmt = RecursiveFixture::Block::Stmt
  block_wrap = RecursiveFixture::Block2::Wrap
  chain_levels = deep_recursion_depth / 2
  block_chain = (1..chain_levels).reduce(block_stmt.new("end", LeanRuntime::Option::None.new)) do |inner, level|
    block_stmt.new("level #{level}", LeanRuntime::Option::Some.new(value: block_wrap.new(inner, level)))
  end
  assert_true(deep_frozen_copy_of?(block_chain, RecursiveFixture.id_block(block_chain)), "a #{chain_levels * 2}-deep chain of mutually recursive types is rebuilt as a frozen deep copy")
  assert_raises(ArgumentError, "bad count at the bottom of a deep mutually recursive chain", match: /\.count #{NEGATIVE_NAT_MESSAGE}/) do
    RecursiveFixture.id_block((1..hostile_depth / 2).reduce(block_stmt.new("end", LeanRuntime::Option::Some.new(value: block_wrap.new(block_stmt.new("x", LeanRuntime::Option::None.new), -1)))) do |inner, level|
      block_stmt.new("level #{level}", LeanRuntime::Option::Some.new(value: block_wrap.new(inner, level)))
    end)
  end

  doc_text = RecursiveFixture::Doc::Text
  doc_meta = RecursiveFixture::Meta
  doc_chain = (1..deep_recursion_depth).reduce(RecursiveFixture::Doc::Empty.new) do |inner, level|
    doc_text.new(doc_meta.new("tag", level), [LeanRuntime::Prod.new(level, inner)])
  end
  assert_true(deep_frozen_copy_of?(doc_chain, RecursiveFixture.id_doc(doc_chain)), "a #{deep_recursion_depth}-deep Doc (recursion through List and Prod, plain structure inside) is rebuilt as a frozen deep copy")
  assert_raises(ArgumentError, "bad structure field at the bottom of a deep Doc", match: /\.info\.tag #{STRING_MESSAGE}, got #<Symbol>\z/) do
    RecursiveFixture.id_doc((1..hostile_depth).reduce(doc_text.new(doc_meta.new(:tag, 1), [])) { |inner, level| doc_text.new(doc_meta.new("tag", level), [LeanRuntime::Prod.new(level, inner)]) })
  end
end

# The deep values above would otherwise stay reachable and slow down every garbage collection that follows.
deep_left_tree = deep_right_tree = deep_rose = guarded_rose = mutual_chain = reversible_list = nil
GC.start

# Reference implementations of the Lean definitions, written without in-place mutation.
reference_rev_onto = ->(xs, acc) { xs.reverse + acc }
reference_collect_prefixes = lambda do |xs, acc, seen|
  xs.each { |x| acc, seen = [x] + acc, [acc] + seen }
  [acc] + seen
end
reference_zigzag = lambda do |xs, a, b|
  xs.each { |x| a, b = b, [x] + a }
  [a, b]
end
[[], [1], [1, 2, 3], (1..50).to_a].each do |xs|
  [[], [9], [7, 8]].each do |acc|
    seen = [acc, [4]]
    other_acc = [5]
    list_args = [xs, acc, seen, other_acc]
    snapshot = Marshal.load(Marshal.dump(list_args))
    assert_eq(reference_rev_onto.call(xs, acc), call_verified(Recursion, :rev_onto, xs, acc), "rev_onto #{xs.size}/#{acc.size}")
    assert_eq(reference_collect_prefixes.call(xs, acc, seen), call_verified(Recursion, :collect_prefixes, xs, acc, seen), "collect_prefixes #{xs.size}/#{acc.size}")
    assert_eq(reference_zigzag.call(xs, acc, other_acc), call_verified(Recursion, :zigzag, xs, acc, other_acc).deconstruct, "zigzag #{xs.size}/#{acc.size}")
    assert_eq(snapshot, list_args, "list arguments passed to Recursion functions are not mutated")
    assert_true([xs, acc, seen, *seen, other_acc].none?(&:frozen?), "list arguments passed to Recursion functions are not frozen")
  end
end

# --- Regressions found in review that need shapes no Example has ---------------------------------------
Dir.mktmpdir do |dir|
  fixture_path = File.join(dir, "ReviewRegressions.lean")
  File.write(fixture_path, <<~LEAN)
    namespace ReviewRegressions

    -- Both snake_case to `foo_bar`: their guards must not collide, and the guard name must still end in `!`.
    structure FooBar where
      amount : Nat
      label : String

    structure Foo_bar where
      amount : Nat
      label : String

    def fooBarAmount (value : FooBar) : Nat := value.amount

    def fooUnderscoreBarAmount (value : Foo_bar) : Nat := value.amount

    -- `>>` binds looser than `-` in Ruby, so the left operand of the saturating `-` needs parentheses.
    def shiftedMinusOne (n : Nat) : Nat := (n >>> 1) - 1

    -- A namespace that is only called `match_1` is not a compiler-generated matcher.
    namespace match_1
    def increment (n : Nat) : Nat := n + 1
    end match_1

    def runtimeSucc (n : Nat) : Nat := n + 1

    -- The compiler runs `runtimeSucc`, not this body, so lowering the body would be wrong.
    @[implemented_by runtimeSucc]
    def modelSucc (n : Nat) : Nat := n

    end ReviewRegressions
  LEAN
  env = elan_env.merge("LEAN_PATH" => [dir, ENV["LEAN_PATH"]].compact.join(File::PATH_SEPARATOR))
  out, err, status = Open3.capture3(env, "lake", "env", "lean", "-R", dir, "-o", File.join(dir, "ReviewRegressions.olean"), fixture_path, chdir: ROOT)
  assert_true(status.success?, "compile review regression fixture (#{out}#{err})")
  generated = File.join(dir, "review_regressions.rb")
  _, err, status = Open3.capture3(
    env, "lake", "exe", "lean_ruby", "transpile", "--module", "ReviewRegressions", "--ruby-module", "ReviewFixture",
    "--standalone", "--out", generated, chdir: ROOT
  )
  assert_true(status.success?, "transpile review regression fixture (#{err})")
  guard_names = File.read(generated).scan(/^\s*def (_guard_\w+!)\(/).flatten
  assert_eq(guard_names.uniq, guard_names, "the two colliding structures get distinct guard names")
  assert_true(guard_names.size >= 2 && guard_names.all? { |guard_name| guard_name.end_with?("!") }, "collision-resolved guard names keep the trailing `!` (#{guard_names})")
  require generated

  # Which of the two classes is called `FooBar` depends on declaration order, so each function is paired
  # with whichever class it accepts.
  data_classes = ReviewFixture.constants.map { |c| ReviewFixture.const_get(c) }.select { |k| k.is_a?(Class) && k.members == %i[amount label] }
  assert_eq(2, data_classes.size, "FooBar and Foo_bar are two separate Ruby classes")
  accepted_by = lambda do |method_name|
    data_classes.select do |klass|
      ReviewFixture.public_send(method_name, klass.new(5, "a"))
      true
    rescue ArgumentError
      false
    end
  end
  assert_eq(1, accepted_by.call(:foo_bar_amount).size, "foo_bar_amount accepts exactly one of the two classes")
  assert_eq(1, accepted_by.call(:foo_underscore_bar_amount).size, "foo_underscore_bar_amount accepts exactly one of the two classes")
  assert_true(accepted_by.call(:foo_bar_amount) != accepted_by.call(:foo_underscore_bar_amount), "the two functions accept different classes")
  assert_eq(3, ReviewFixture.shifted_minus_one(8), "(8 >>> 1) - 1 is 3, not 8 >> (1 - 1)")
  assert_eq(0, ReviewFixture.shifted_minus_one(1), "(1 >>> 1) - 1 saturates at 0")
  assert_eq(5, ReviewFixture.increment(4), "a definition inside a namespace named match_1 is exported")

  _, err, status = Open3.capture3(
    env, "lake", "exe", "lean_ruby", "transpile", "--module", "ReviewRegressions", "--decl", "ReviewRegressions.modelSucc",
    "--ruby-module", "ReviewFixtureRejected", "--standalone", "--out", File.join(dir, "rejected.rb"), chdir: ROOT
  )
  assert_true(!status.success? && err.include?("implemented_by"), "an explicit --decl on an @[implemented_by] definition is rejected (#{err})")
end

# --- Examples.NameCollisions ----------------------------------------------------------------------
span = call_verified(NameCollisions, :mk_span, 10, 20, "payload")
assert_eq(%i[end_val end_val_2 foo_bar foo_bar_2 hash_field inspect_field to_h_field], NameCollisions::Span.members, "Span members are distinct Ruby names")
assert_eq([10, 20, 1, 2, "payload", 3, 4], span.deconstruct, "Span field positions survive name normalization (`end` vs `endVal`, `fooBar` vs `foo_bar`)")
assert_eq(10 + 20 + 1 + 2 + 3 + 4, call_verified(NameCollisions, :span_total, span), "span_total")
assert_eq("payload", call_verified(NameCollisions, :span_hash, span), "span_hash returns the `hash : String` field")
assert_true(span.hash.is_a?(Integer), "the `hash` field does not replace Data#hash")
assert_true(span.inspect.is_a?(String) && span.to_h.is_a?(Hash), "`inspect` / `toH` fields do not replace Data#inspect / Data#to_h")
equal_spans = [span, call_verified(NameCollisions, :mk_span, 10, 20, "payload")]
assert_eq(1, equal_spans.uniq.size, "[span, equal_span].uniq works (Data#hash and #eql? intact)")
assert_eq(1, { span => 1 }.merge({ equal_spans[1] => 2 }).size, "equal spans collide as Hash keys")
assert_true(span != call_verified(NameCollisions, :mk_span, 10, 20, "other"), "spans differing only in the `hash` field are different")

# Lean declarations named like Kernel/Module methods are exported under a suffixed name, and the original
# Kernel/Module method must stay reachable.
colliding_wrappers = {
  method: [:method_fn, 1], format: [:format_fn, 2], select: [:select_fn, 3], puts: [:puts_fn, 4], private: [:private_fn, 5],
  include: [:include_fn, 6], test: [:test_fn, 7], initialize: [:initialize_fn, 8], then: [:then_val, 9], tap: [:tap_fn, 10],
  define_method: [:define_method_fn, 11], instance_variable_get: [:instance_variable_get_fn, 12]
}
colliding_wrappers.each do |object_method, (wrapper, increment)|
  assert_true(NameCollisions.method(object_method).owner != NameCollisions, "NameCollisions does not override Object##{object_method}")
  assert_true(NameCollisions.public_instance_methods(false).include?(wrapper), "#{wrapper} is exported")
  assert_eq(5 + increment, call_verified(NameCollisions, wrapper, 5), "#{wrapper}(5) matches the Lean definition")
end
assert_eq(true, NameCollisions.respond_to?(:method) && NameCollisions.method(:format_fn).call(0) == 2, "NameCollisions.method(:name) still reflects methods")

big_input = (0...100_000).to_a
[
  [:count_up, [100_000], (0...100_000).to_a],
  [:bump, [big_input], big_input.map { |x| x + 1 }],
  [:keep_even, [big_input], big_input.select(&:even?)]
].each do |name, args, expected|
  original = Marshal.load(Marshal.dump(args))
  actual = call_verified(NameCollisions, name, *args)
  assert_eq(expected, actual, "#{name} on 100000 elements")
  assert_eq(original, args, "#{name} does not modify its input")
  assert_true(args.grep(Array).none?(&:frozen?), "#{name} does not freeze the caller's array")
end

# --- Examples.NestedStructs -----------------------------------------------------------------------
# `Money` (one Nat field) and `CurrencyTag` (one Currency field) collapse to their field, so both the
# guards and the bodies must treat the container's field as the bare value.
invoice = call_verified(NestedStructs, :make_invoice, 100)
assert_eq(NestedStructs::Invoice.new(100, 1), invoice, "make_invoice stores the collapsed Money as a bare Nat")
assert_eq(101, call_verified(NestedStructs, :invoice_grand_total_cents, invoice), "invoice_grand_total_cents on make_invoice output")
assert_eq(5, call_verified(NestedStructs, :add_money, 2, 3), "add_money")
assert_eq(6, call_verified(NestedStructs, :sum_coins, [1, 2, 3]), "sum_coins")
assert_eq(6, call_verified(NestedStructs, :wallet_total_cents, NestedStructs::Wallet.new([1, 2, 3], "owner")), "wallet_total_cents")
assert_eq(true, call_verified(NestedStructs, :is_yen_price, NestedStructs::Price.new(NestedStructs::Currency::Yen.new, 5)), "is_yen_price Yen")
assert_eq(false, call_verified(NestedStructs, :is_yen_price, NestedStructs::Price.new(NestedStructs::Currency::Usd.new, 5)), "is_yen_price Usd")
assert_eq(3, call_verified(NestedStructs, :order_line_amount, NestedStructs::OrderLine.new(3, "note")), "order_line_amount")
# Documented gap: the `isPositive : amount > 0` Prop is not enforced at the Ruby boundary.
assert_eq(0, NestedStructs.order_line_amount(NestedStructs::OrderLine.new(0, "note")), "Prop invariant of PositiveQuantity is not enforced")
assert_raises(ArgumentError, "make_invoice rejects negative Nat", match: /\Acents #{NEGATIVE_NAT_MESSAGE}/) { NestedStructs.make_invoice(-1) }
assert_raises(ArgumentError, "Invoice with negative collapsed total", match: /\Ai\.total #{NEGATIVE_NAT_MESSAGE}/) do
  NestedStructs.invoice_grand_total_cents(NestedStructs::Invoice.new(-1, 1))
end
assert_raises(ArgumentError, "Invoice with non-Integer tax", match: /\Ai\.tax #{NAT_MESSAGE}, got #<String bytesize=1>/) do
  NestedStructs.invoice_grand_total_cents(NestedStructs::Invoice.new(1, "x"))
end
assert_raises(ArgumentError, "Wallet with negative coin", match: /\Aw\.coins\[1\] #{NEGATIVE_NAT_MESSAGE}/) do
  NestedStructs.wallet_total_cents(NestedStructs::Wallet.new([1, -2], "owner"))
end
assert_raises(ArgumentError, "Wallet with non-String owner", match: /\Aw\.owner #{STRING_MESSAGE}, got #<Integer>/) do
  NestedStructs.wallet_total_cents(NestedStructs::Wallet.new([1], 5))
end
assert_raises(ArgumentError, "Price whose collapsed CurrencyTag is not a Currency", match: /\Ap\.tag must be Currency, got #<Symbol>/) do
  NestedStructs.is_yen_price(NestedStructs::Price.new(:yen, 5))
end

# --- Examples.NeutralBusiness ---------------------------------------------------------------------
covered = NeutralBusiness::Order.new(2, 5, 3)
assert_eq(10, call_verified(NeutralBusiness, :gross, covered), "gross is units * unit_price")
assert_eq(7, call_verified(NeutralBusiness, :spec_total, covered), "covered discount is subtracted")
assert_eq(7, call_verified(NeutralBusiness, :impl_total, covered), "saturating total agrees when the discount is covered")
uncovered = NeutralBusiness::Order.new(1, 1, 5)
assert_eq(0, call_verified(NeutralBusiness, :spec_total, uncovered), "uncovered discount yields 0")
assert_eq(0, call_verified(NeutralBusiness, :impl_total, uncovered), "saturating subtraction also yields 0")
assert_true(call_verified(NeutralBusiness, :spec_total, covered) != 99, "covered total is not an independent wrong expected value")
assert_raises(ArgumentError, "negative units Nat", match: /\Ao\.units #{NEGATIVE_NAT_MESSAGE}/) do
  NeutralBusiness.gross(NeutralBusiness::Order.new(-1, 1, 0))
end
assert_raises(ArgumentError, "non-Order rejected", match: /\Ao must be Order, got #<Hash>/) do
  NeutralBusiness.spec_total({ units: 1, unit_price: 1, discount: 0 })
end

# --- CLI options and the fixture-driven name collision tests ----------------------------------------
# BEGIN/END are Ruby keywords: `module BEGIN` does not parse, so the CLI must refuse them up front.
%w[BEGIN END Outer::BEGIN Outer::END BEGIN::Inner END::Inner].each do |name|
  out, err, status = Open3.capture3(
    elan_env, "lake", "exe", "lean_ruby", "transpile", "--module", "Examples.PaidLeave",
    "--ruby-module", name, chdir: ROOT
  )
  assert_true(!status.success? && err.include?("invalid --ruby-module"), "reject reserved Ruby module #{name}")
  assert_eq("", out, "no Ruby generated for #{name}")
end

# Standalone double-require check (without already-initialized constant warnings under ruby -w)
Dir.mktmpdir do |dir|
  s1 = File.join(dir, "s1.rb")
  s2 = File.join(dir, "s2.rb")
  _, err1, st1 = Open3.capture3(elan_env, "lake", "exe", "lean_ruby", "transpile", "--module", "Examples.PaidLeave", "--ruby-module", "StandalonePaid", "--standalone", "--out", s1, chdir: ROOT)
  raise err1 unless st1.success?
  _, err2, st2 = Open3.capture3(elan_env, "lake", "exe", "lean_ruby", "transpile", "--module", "Examples.Shadowing", "--ruby-module", "StandaloneShadow", "--standalone", "--out", s2, chdir: ROOT)
  raise err2 unless st2.success?
  out, err, st = Open3.capture3("ruby", "-w", "-r#{s1}", "-r#{s2}", "-e", "p [StandalonePaid.remaining_leave(10, 3), StandaloneShadow.shadow(5, 2)]")
  assert_true(st.success?, "multi-standalone load succeeded")
  assert_eq("", err.strip, "multi-standalone load emits zero ruby -w warnings")
  assert_eq("[7, 26]", out.strip, "multi-standalone output matches")

  # --no-guards: guards omitted, logic intact
  ng = File.join(dir, "ng.rb")
  _, err3, st3 = Open3.capture3(elan_env, "lake", "exe", "lean_ruby", "transpile", "--module", "Examples.PaidLeave", "--ruby-module", "NoGuardPaid", "--no-guards", "--standalone", "--out", ng, chdir: ROOT)
  raise err3 unless st3.success?
  assert_true(!File.read(ng).include?("LeanRuntime.nat!("), "--no-guards emits no nat! guards")
  out4, _, st4 = Open3.capture3("ruby", "-w", "-r#{ng}", "-e", "p NoGuardPaid.remaining_leave(10, 3)")
  assert_true(st4.success? && out4.strip == "7", "--no-guards output runs")

  # --decl: restricts exports; unknown names fail cleanly
  dd = File.join(dir, "decl.rb")
  _, err5, st5 = Open3.capture3(elan_env, "lake", "exe", "lean_ruby", "transpile", "--module", "Examples.PaidLeave", "--ruby-module", "DeclPaid", "--decl", "Examples.PaidLeave.remainingLeave", "--standalone", "--out", dd, chdir: ROOT)
  raise err5 unless st5.success?
  out6, _, st6 = Open3.capture3("ruby", "-w", "-r#{dd}", "-e", "p DeclPaid.public_instance_methods(false)")
  assert_true(st6.success? && out6.strip == "[:remaining_leave]", "--decl restricts public API")
  _, err7, st7 = Open3.capture3(elan_env, "lake", "exe", "lean_ruby", "transpile", "--module", "Examples.PaidLeave", "--decl", "Nope", "--out", File.join(dir, "nope.rb"), chdir: ROOT)
  assert_true(!st7.success? && err7.include?("not found"), "--decl unknown name fails with clear error")
end

# test/NameCollisions.lean also covers inductive constructor fields and a user declaration named like a
# compiler-generated helper (`calculatePaySlip__local_1`), which Examples.NameCollisions does not.
Dir.mktmpdir do |dir|
  env = elan_env.merge("LEAN_PATH" => [dir, ENV["LEAN_PATH"]].compact.join(File::PATH_SEPARATOR))
  olean = File.join(dir, "NameCollisions.olean")
  out, err, status = Open3.capture3(env, "lake", "env", "lean", "-R", "test", "-o", olean, "test/NameCollisions.lean", chdir: ROOT)
  assert_true(status.success?, "compile name collision fixture (#{out}#{err})")

  run_fixture = lambda do |mod, declarations, code|
    generated = File.join(dir, "#{mod}.rb")
    decl_args = declarations.flat_map { |decl| ["--decl", decl] }
    _, err, status = Open3.capture3(
      env, "lake", "exe", "lean_ruby", "transpile", "--module", "NameCollisions",
      "--ruby-module", mod, *decl_args, "--standalone", "--out", generated, chdir: ROOT
    )
    assert_true(status.success?, "transpile #{mod} (#{err})")
    out, err, status = Open3.capture3(RbConfig.ruby, "-w", "-rjson", "-r#{generated}", "-e", code)
    assert_true(status.success?, "load and execute #{mod} (#{err})")
    assert_eq("", err, "#{mod} emits no Ruby warnings")
    JSON.parse(out)
  end

  fields = run_fixture.call("FieldNames", %w[NameCollisions.pairDifference NameCollisions.entryDifference], <<~'RUBY')
    pair = FieldNames::Pair.new(2, 9)
    entry = FieldNames::Entry::Pair.new(3, 11)
    puts JSON.generate([pair.members, FieldNames.pair_difference(pair), entry.members, FieldNames.entry_difference(entry)])
  RUBY
  pair_fields, pair_value, entry_fields, entry_value = fields
  assert_eq(2, pair_fields.uniq.size, "structure fields remain distinct after Ruby name normalization")
  assert_eq(7, pair_value, "structure field positions survive normalization")
  assert_eq(2, entry_fields.uniq.size, "inductive constructor fields remain distinct after Ruby name normalization")
  assert_eq(8, entry_value, "inductive field positions survive normalization")

  payroll_decls = %w[Examples.Payroll.calculatePaySlip Examples.Payroll.calculatePaySlip__local_1]
  slip, source_value = run_fixture.call("LiftedNames", payroll_decls, <<~'RUBY')
    inp = LiftedNames::PayrollInput.new(LiftedNames::EmploymentType::FullTime.new, 200, 0, 0, 20, 10)
    slip = LiftedNames.calculate_pay_slip(inp)
    puts JSON.generate([slip.deconstruct, LiftedNames.examples_payroll_calculate_pay_slip_local_1(1, 2, 3, 4)])
  RUBY
  assert_eq([200, 40, 150], slip, "lifted join point still calls the compiler-generated helper")
  assert_eq(10, source_value, "user declaration sharing the old helper name remains callable")

  header = File.readlines(File.join(dir, "FieldNames.rb")).find { |line| line.start_with?("# Verified & erased theorems:") }
  assert_true(header&.include?("NameCollisions.provedTheorem"), "approved theorem is listed in the generated header")
  assert_true(!header.include?("NameCollisions.assumedTheorem"), "theorem depending on a custom axiom is excluded")
end

puts "[5/6] Comparing the generated Ruby with Lean on seeded random vectors..."
puts "      #{RANDOM_CASES_PER_SECTION} vectors per section, seed #{RANDOM_SEED}"
random_generator = Random.new(RANDOM_SEED)

NAT_BOUNDARY_VALUES = [0, 1, 2, 255, 256, 2**31 - 1, 2**31, 2**32, 2**53, 2**63 - 1, 2**63, 2**64 - 1, 2**64, 10**20].freeze
NAT_UPPER_BOUND = 10**20
ROLE_KINDS = %w[admin manager member].freeze
# "HR" / " hr " are deliberately unnormalized: Lean compares department ids byte-exactly, so they must
# not match "hr" (normalization is the Rails boundary's job, see DepartmentName).
DEPARTMENTS = ["hr", "eng", "", "日本語", "HR", " hr "].freeze
LEAVE_ACTIONS = %w[view request approve].freeze

# Mixes uniform values with the boundary values and the maximum, where off-by-one and width bugs show up.
def random_nat(rng, upper_bound = NAT_UPPER_BOUND)
  case rng.rand(4)
  when 0 then NAT_BOUNDARY_VALUES.select { |v| v <= upper_bound }.sample(random: rng)
  when 1 then rng.rand(0..[upper_bound, 100].min)
  when 2 then rng.rand(0..upper_bound)
  else upper_bound - rng.rand(0..[upper_bound, 3].min)
  end
end

def random_int(rng)
  magnitude = random_nat(rng)
  rng.rand(2).zero? ? magnitude : -magnitude
end

# A value within one of `center`, clamped at zero: the neighbourhood of a threshold.
def near(rng, center)
  [center + rng.rand(-1..1), 0].max
end

def random_role(rng)
  kind = ROLE_KINDS.sample(random: rng)
  [kind, kind == "admin" ? "" : DEPARTMENTS.sample(random: rng)]
end

# Any Unicode scalar value (surrogates are not valid Lean `Char`s).
def random_string(rng)
  Array.new(rng.rand(0..8)) { rng.rand(2).zero? ? rng.rand(0x20..0x7E) : [rng.rand(0..0xD7FF), rng.rand(0xE000..0x10FFFF)].sample(random: rng) }.pack("U*")
end

def random_paid_leave(rng)
  total = random_nat(rng)
  used = rng.rand(2).zero? ? near(rng, total) : random_nat(rng)
  remaining = [total - used, 0].max
  min_tenure = rng.rand(0..24)
  {
    "total" => total, "used" => used,
    "requested" => rng.rand(2).zero? ? near(rng, remaining) : random_nat(rng),
    "tenure" => rng.rand(2).zero? ? near(rng, min_tenure) : rng.rand(0..48),
    "max_carryover" => rng.rand(2).zero? ? near(rng, total) : random_nat(rng),
    "min_tenure_months" => min_tenure, "allow_negative" => rng.rand(2).zero?
  }
end

def random_payroll(rng)
  emp_kind = %w[full_time part_time contractor].sample(random: rng)
  emp_rate = rng.rand(0..80_000)
  base = rng.rand(2).zero? ? random_nat(rng) : rng.rand(0..1_000_000)
  hours = rng.rand(0..200)
  overtime_rate = rng.rand(0..100_000)
  tax_percent = rng.rand(2).zero? ? [0, 1, 99, 100, 101].sample(random: rng) : rng.rand(0..200)
  gross = case emp_kind
          when "full_time" then base + hours * overtime_rate
          when "part_time" then base + hours * emp_rate
          else emp_rate + base
          end
  after_tax = gross - gross * [tax_percent, 100].min / 100
  {
    "emp_kind" => emp_kind, "emp_rate" => emp_rate, "base" => base, "overtime_hours" => hours,
    "overtime_rate" => overtime_rate, "tax_percent" => tax_percent,
    "deduction" => rng.rand(2).zero? ? near(rng, after_tax) : random_nat(rng)
  }
end

def random_authorization(rng)
  role_kind, role_dept = random_role(rng)
  limit = rng.rand(2).zero? ? rng.rand(0..10_000) : random_nat(rng)
  {
    "role_kind" => role_kind, "role_dept" => role_dept,
    "action_kind" => %w[read approve delete].sample(random: rng), "action_amount" => rng.rand(2).zero? ? near(rng, limit) : random_nat(rng),
    "res_dept" => DEPARTMENTS.sample(random: rng), "res_archived" => rng.rand(2).zero?, "res_limit" => limit
  }
end

def random_leave_authorization(rng)
  actor_kind, actor_dept = random_role(rng)
  owner_kind, owner_dept = random_role(rng)
  {
    "actor_id" => rng.rand(1..4), "actor_role_kind" => actor_kind, "actor_role_dept" => actor_dept,
    "action" => LEAVE_ACTIONS.sample(random: rng), "owner_id" => rng.rand(1..4),
    "owner_role_kind" => owner_kind, "owner_role_dept" => owner_dept
  }
end

def random_supervises(rng)
  supervisor_kind, supervisor_dept = random_role(rng)
  subordinate_kind, subordinate_dept = random_role(rng)
  { "supervisor_kind" => supervisor_kind, "supervisor_dept" => supervisor_dept,
    "subordinate_kind" => subordinate_kind, "subordinate_dept" => subordinate_dept }
end

LIST_AND_OPTION_GENERATORS = [
  ->(rng) { { "kind" => "nat_list", "xs" => Array.new(rng.rand(0..10)) { random_nat(rng) } } },
  ->(rng) { { "kind" => "int_filter", "xs" => Array.new(rng.rand(0..10)) { random_int(rng) } } },
  ->(rng) { { "kind" => "int_divmod", "a" => random_int(rng), "b" => rng.rand(8).zero? ? 0 : random_int(rng) } },
  ->(rng) { { "kind" => "nat_divmod", "a" => random_nat(rng), "b" => rng.rand(8).zero? ? 0 : random_nat(rng) } },
  ->(rng) { { "kind" => "nat_shr", "a" => random_nat(rng), "b" => rng.rand(0..130) } },
  ->(rng) { { "kind" => "opt_add", "opt" => rng.rand(2).zero? ? nil : random_nat(rng), "y" => random_nat(rng) } },
  ->(rng) { { "kind" => "safe_div_opt", "a" => random_nat(rng), "b" => rng.rand(8).zero? ? 0 : random_nat(rng) } },
  ->(rng) { { "kind" => "greet", "name" => random_string(rng), "vip" => rng.rand(2).zero? } },
  ->(rng) { { "kind" => "string_size", "s" => random_string(rng) } }
].freeze

EDGE_CASE_GENERATORS = [
  ->(rng) { { "kind" => "arith", "n" => random_nat(rng), "i" => random_int(rng) } },
  ->(rng) { { "kind" => "sum_list_tr", "xs" => Array.new(rng.rand(0..10)) { random_nat(rng) }, "acc" => random_nat(rng) } },
  ->(rng) { { "kind" => "format_int", "i" => random_int(rng) } }
].freeze

def generate_random_vectors(rng, count)
  per_kind = ->(generators) { Array.new(count) { |i| generators[i % generators.size].call(rng) } }
  {
    "paid_leave" => Array.new(count) { random_paid_leave(rng) },
    "payroll" => Array.new(count) { random_payroll(rng) },
    "authorization" => Array.new(count) { random_authorization(rng) },
    "leave_authorization" => Array.new(count) { random_leave_authorization(rng) },
    "supervises" => Array.new(count) { random_supervises(rng) },
    "list_and_option" => per_kind.call(LIST_AND_OPTION_GENERATORS),
    "shadowing" => Array.new(count) { { "a" => random_nat(rng), "b" => random_nat(rng) } },
    "edge_cases" => per_kind.call(EDGE_CASE_GENERATORS),
    "name_collisions" => Array.new(count) do |i|
      if i.even?
        { "kind" => "nat_pow_shl", "a" => random_nat(rng), "b" => rng.rand(0..80) }
      else
        { "kind" => "public", "n" => random_nat(rng, 100), "a" => random_nat(rng), "b" => random_nat(rng),
          "hash" => random_string(rng), "items" => Array.new(rng.rand(0..12)) { random_nat(rng) } }
      end
    end,
    "neutral_business" => Array.new(count) {
      { "units" => random_nat(rng), "unit_price" => random_nat(rng), "discount" => random_nat(rng) }
    },
    "recursion" => Array.new(count) do |i|
      xs = Array.new(rng.rand(0..20)) { random_nat(rng) }
      acc = Array.new(rng.rand(0..4)) { random_nat(rng) }
      case i % 7
      when 0 then { "kind" => "parity", "n" => random_nat(rng, 100_000) }
      when 1 then { "kind" => "sum_list", "xs" => xs }
      when 2 then { "kind" => "option_loop", "n" => random_nat(rng, 100_000), "start" => rng.rand(2).zero? ? nil : random_nat(rng) }
      when 3 then { "kind" => "rev_onto", "xs" => xs, "acc" => acc }
      when 4 then { "kind" => "collect_prefixes", "xs" => xs, "acc" => acc, "seen" => [Array.new(rng.rand(0..4)) { random_nat(rng) }] }
      when 5 then { "kind" => "zigzag", "xs" => xs, "a" => acc, "b" => Array.new(rng.rand(0..4)) { random_nat(rng) } }
      when 6 then { "kind" => "tree", "depth" => rng.rand(0..12), "tree" => random_recursion_tree(rng) }
      end
    end,
    "nested_structs" => Array.new(count) do |i|
      case i % 5
      when 0 then { "kind" => "invoice", "cents" => random_nat(rng), "tax" => random_nat(rng) }
      when 1 then { "kind" => "money", "a" => random_nat(rng), "b" => random_nat(rng) }
      when 2 then { "kind" => "wallet", "coins" => Array.new(rng.rand(0..12)) { random_nat(rng) }, "owner" => random_string(rng) }
      when 3 then { "kind" => "price", "currency" => %w[yen usd].sample(random: rng), "cents" => random_nat(rng) }
      when 4 then { "kind" => "order_line", "amount" => random_nat(rng) + 1, "note" => random_string(rng) }
      end
    end
  }
end

def random_recursion_tree(rng, depth = 0)
  return { "tag" => "leaf", "value" => random_nat(rng) } if depth >= 5 || rng.rand(3).zero?

  { "tag" => "node", "left" => random_recursion_tree(rng, depth + 1),
    "right" => random_recursion_tree(rng, depth + 1) }
end

submitted_random_vectors = generate_random_vectors(random_generator, RANDOM_CASES_PER_SECTION)
random_oracle = Dir.mktmpdir do |dir|
  input_path = File.join(dir, "random_vectors.json")
  File.write(input_path, JSON.generate(submitted_random_vectors))
  run_oracle!("--input", input_path)
end
ORACLE_SECTIONS.each do |section|
  assert_eq(RANDOM_CASES_PER_SECTION, random_oracle.fetch(section).size, "oracle returned every random #{section} vector")
  # The Ruby comparison reads the inputs back from the returned rows, so a reordered, dropped or
  # duplicated row would otherwise compare Ruby against the wrong input and still pass the count check.
  submitted_random_vectors.fetch(section).each_with_index do |submitted_row, index|
    submitted_row.each do |field, submitted_value|
      assert_eq(submitted_value, random_oracle.fetch(section).fetch(index).fetch(field), "oracle echoes #{section}[#{index}].#{field}")
    end
  end
end
verify_oracle_payload!(random_oracle, "random(seed=#{RANDOM_SEED})")

# The Lean theorems, restated on the values Lean returned (and the generated Ruby has just been shown to equal).
random_oracle.fetch("paid_leave").each_with_index do |c, i|
  assert_true(c["remaining"] <= c["total"], "prop remaining_leave_le_total (#{i})")
  assert_eq(0, c["remaining"], "prop remaining_leave_zero_when_exceeded (#{i})") if c["total"] <= c["used"]
  assert_true(c["carryover"] <= c["max_carryover"] && c["carryover"] <= c["total"], "prop carryover bounds (#{i})")
  assert_true(c["decision"]["remaining_after"] <= c["total"], "prop approved_never_exceeds_total (#{i})") if c["decision"]["tag"] == "approved"
end
random_oracle.fetch("payroll").each_with_index do |c, i|
  assert_true(c["slip"]["tax_amount"] <= c["slip"]["gross_pay"], "prop tax_amount_le_gross (#{i})")
  assert_true(c["slip"]["net_pay"] <= c["slip"]["gross_pay"], "prop net_pay_le_gross (#{i})")
end
random_oracle.fetch("list_and_option").each_with_index do |c, i|
  case c["kind"]
  when "nat_list"
    assert_eq(c["xs"].sum, c["sum"], "prop sum_list matches Array#sum (#{i})")
    assert_eq(c["xs"].length, c["inc"].length, "prop increment_all_length (#{i})")
  when "safe_div_opt"
    assert_eq({ "tag" => "none" }, c["result"], "prop safe_divide_opt_zero (#{i})") if c["b"].zero?
  end
end
random_nat_lists = random_oracle.fetch("list_and_option").select { |c| c["kind"] == "nat_list" }
random_nat_lists.each_cons(2).with_index do |(a, b), i|
  assert_eq(a["sum"] + b["sum"], call_verified(ListAndOption, :sum_list, a["xs"] + b["xs"]), "prop sum_list_append (#{i})")
end
random_oracle.fetch("edge_cases").select { |c| c["kind"] == "sum_list_tr" }.each_with_index do |c, i|
  assert_eq(call_verified(ListAndOption, :sum_list, c["xs"]) + c["acc"], c["result"], "prop sum_list_tr matches sum_list (#{i})")
end
random_oracle.fetch("neutral_business").each_with_index do |c, i|
  assert_eq(c["spec_total"], c["impl_total"], "prop specTotal_eq_implTotal (#{i})")
end
random_vector_count = oracle_vector_count(random_oracle)

puts "[6/6] Checking that every exported method was exercised, then summarizing..."
EXPECTED_PUBLIC_API.each do |example_name, public_methods|
  mod = Object.const_get(example_name)
  unreached = public_methods.reject { |name| @exercised_methods.include?([mod, name]) }
  assert_eq([], unreached, "#{example_name} public methods never reached by an oracle vector or regression test")
end

puts "ALL DIFFERENTIAL, SECURITY & REGRESSION CHECKS PASSED " \
     "(#{@assertions} assertions; generated Ruby tested equal to Lean on #{fixed_vector_count} fixed and " \
     "#{random_vector_count} random vectors, seed=#{RANDOM_SEED})."
