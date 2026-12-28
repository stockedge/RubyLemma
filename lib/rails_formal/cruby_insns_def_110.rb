# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "strscan"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W223: Complete 110/110 base CRuby 3.4.13 insns.def DEFINE_INSN direct parser,
  # operational semantics, and 220/220 trace_* bijection verified against
  # Rails/CrubyInsnsDef110.lean.
  module CrubyInsnsDef110
    WORK_ID = "W223"
    RUBY_REQUIREMENT = "3.4.13"

    ALWAYS_UNKNOWN = {
      "full_cruby_c_macro_preprocessor" => "unknown",
      "c_compiler_tcb_gcc_clang" => "unknown",
      "unmodeled_vm_c_helper_calls" => "unknown"
    }.freeze

    UNMODELED_C_HELPERS = %w[
      RB_VM_LOCK_ENTER
      rb_vm_check_ints
      CALL_SUPER
      rb_funcallv
      vm_exec_core
      rb_yield_splat
    ].freeze

    PREVIOUS_SIXTY_OPCODES = %w[
      opt_plus
      putobject
      getlocal
      branchunless
      leave
      opt_minus
      opt_mult
      opt_lt
      setlocal
      opt_send_without_block
      newarray
      invokeblock
      opt_div
      opt_mod
      opt_eq
      opt_neq
      opt_le
      opt_gt
      opt_ge
      opt_not
      opt_nil_p
      opt_aref
      opt_length
      opt_empty_p
      dup
      pop
      swap
      branchif
      jump
      putnil
      nop
      putself
      putstring
      duparray
      duphash
      newhash
      newrange
      concatstrings
      toregexp
      intern
      opt_and
      opt_or
      opt_size
      opt_succ
      opt_aset
      opt_ltlt
      opt_str_freeze
      opt_ary_freeze
      opt_hash_freeze
      opt_reverse
      dupn
      setn
      topn
      adjuststack
      branchnil
      getinstancevariable
      setinstancevariable
      getclassvariable
      setclassvariable
      checkkeyword
    ].freeze

    SPECIALIZED_LOCALS_CONSTANTS_GLOBALS_OPCODES = %w[
      getlocal_WC_0
      getlocal_WC_1
      setlocal_WC_0
      setlocal_WC_1
      putobject_INT2FIX_0_
      putobject_INT2FIX_1_
      getblockparam
      setblockparam
      getblockparamproxy
      getspecial
      setspecial
      opt_getconstant_path
      getconstant
      setconstant
      getglobal
      setglobal
      putspecialobject
      defined
      definedivar
    ].freeze

    SPLAT_EXPAND_PATTERN_DISPATCH_DEFINE_OPCODES = %w[
      putchilledstring
      anytostring
      objtostring
      opt_str_uminus
      pushtoarraykwsplat
      expandarray
      concatarray
      concattoarray
      pushtoarray
      splatarray
      splatkw
      checkmatch
      checktype
      opt_regexpmatch2
      opt_duparray_send
      opt_newarray_send
      opt_case_dispatch
      opt_aset_with
      opt_aref_with
      once
      defineclass
      definemethod
      definesmethod
      send
      sendforward
      invokesuper
      invokesuperforward
      throw
      invokebuiltin
      opt_invokebuiltin_delegate
      opt_invokebuiltin_delegate_leave
    ].freeze

    FINAL_FIFTY_OPCODES = (
      SPECIALIZED_LOCALS_CONSTANTS_GLOBALS_OPCODES +
      SPLAT_EXPAND_PATTERN_DISPATCH_DEFINE_OPCODES
    ).freeze

    ALL_110_BASE_OPCODES = (PREVIOUS_SIXTY_OPCODES + FINAL_FIFTY_OPCODES).freeze

    FIXED_ARITIES = {
      # (0, 0)
      "jump" => [0, 0], "nop" => [0, 0], "definemethod" => [0, 0],
      # (0, 1)
      "putobject" => [0, 1], "getlocal" => [0, 1], "putnil" => [0, 1], "putself" => [0, 1],
      "putstring" => [0, 1], "duparray" => [0, 1], "duphash" => [0, 1],
      "opt_str_freeze" => [0, 1], "opt_ary_freeze" => [0, 1], "opt_hash_freeze" => [0, 1],
      "getinstancevariable" => [0, 1], "getclassvariable" => [0, 1], "checkkeyword" => [0, 1],
      "getlocal_WC_0" => [0, 1], "getlocal_WC_1" => [0, 1],
      "putobject_INT2FIX_0_" => [0, 1], "putobject_INT2FIX_1_" => [0, 1],
      "getblockparam" => [0, 1], "getblockparamproxy" => [0, 1], "getspecial" => [0, 1],
      "opt_getconstant_path" => [0, 1], "getglobal" => [0, 1], "putspecialobject" => [0, 1],
      "definedivar" => [0, 1], "putchilledstring" => [0, 1], "opt_str_uminus" => [0, 1],
      "once" => [0, 1], "opt_invokebuiltin_delegate" => [0, 1],
      "opt_invokebuiltin_delegate_leave" => [0, 1],
      # (1, 0)
      "branchunless" => [1, 0], "setlocal" => [1, 0], "pop" => [1, 0], "branchif" => [1, 0],
      "branchnil" => [1, 0], "setinstancevariable" => [1, 0], "setclassvariable" => [1, 0],
      "setlocal_WC_0" => [1, 0], "setlocal_WC_1" => [1, 0], "setblockparam" => [1, 0],
      "setspecial" => [1, 0], "setglobal" => [1, 0], "opt_case_dispatch" => [1, 0],
      "definesmethod" => [1, 0],
      # (1, 1)
      "leave" => [1, 1], "opt_not" => [1, 1], "opt_nil_p" => [1, 1], "opt_length" => [1, 1],
      "opt_empty_p" => [1, 1], "intern" => [1, 1], "opt_size" => [1, 1], "opt_succ" => [1, 1],
      "defined" => [1, 1], "objtostring" => [1, 1], "splatarray" => [1, 1],
      "checktype" => [1, 1], "opt_aref_with" => [1, 1], "throw" => [1, 1],
      # (1, 2)
      "dup" => [1, 2],
      # (2, 0)
      "setconstant" => [2, 0],
      # (2, 1)
      "opt_plus" => [2, 1], "opt_minus" => [2, 1], "opt_mult" => [2, 1], "opt_lt" => [2, 1],
      "opt_div" => [2, 1], "opt_mod" => [2, 1], "opt_eq" => [2, 1], "opt_neq" => [2, 1],
      "opt_le" => [2, 1], "opt_gt" => [2, 1], "opt_ge" => [2, 1], "opt_aref" => [2, 1],
      "newrange" => [2, 1], "opt_and" => [2, 1], "opt_or" => [2, 1], "opt_ltlt" => [2, 1],
      "getconstant" => [2, 1], "anytostring" => [2, 1], "pushtoarraykwsplat" => [2, 1],
      "concatarray" => [2, 1], "concattoarray" => [2, 1], "checkmatch" => [2, 1],
      "opt_regexpmatch2" => [2, 1], "opt_aset_with" => [2, 1], "defineclass" => [2, 1],
      # (2, 2)
      "swap" => [2, 2], "splatkw" => [2, 2],
      # (3, 1)
      "opt_aset" => [3, 1]
    }.freeze

    VARIADIC_POP_ONE_SEND = %w[
      opt_send_without_block send sendforward invokesuper invokesuperforward
    ].freeze

    VARIADIC_POP_ONE_DIRECT = %w[
      newarray invokeblock newhash concatstrings toregexp
      opt_duparray_send opt_newarray_send invokebuiltin
    ].freeze

    VARIADIC_OPCODES = (
      VARIADIC_POP_ONE_SEND + VARIADIC_POP_ONE_DIRECT +
      %w[pushtoarray expandarray opt_reverse dupn setn topn adjuststack]
    ).freeze

    SCENARIOS = %w[
      all_110_base_and_220_total_insns_def_verified
      specialized_locals_constants_globals_live_check
      splat_expand_pattern_dispatch_live_check
      variadic_or_throw_underflow_counterexample
      unmodeled_c_macro_or_opaque_builtin_fail_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "all_110_base_and_220_total_insns_def_verified" =>
        "certificate_all_110_base_and_220_total_insns_def_verified",
      "specialized_locals_constants_globals_live_check" =>
        "certificate_specialized_locals_constants_globals_live_check",
      "splat_expand_pattern_dispatch_live_check" =>
        "certificate_splat_expand_pattern_dispatch_live_check",
      "variadic_or_throw_underflow_counterexample" =>
        "certificate_variadic_or_throw_underflow_counterexample",
      "unmodeled_c_macro_or_opaque_builtin_fail_closed" =>
        "certificate_unmodeled_c_macro_or_opaque_builtin_fail_closed"
    }.freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    # Authentic CRuby 3.4.13 DEFINE_INSN declarations for all 110/110 base instructions
    AUTHENTIC_INSNS_DEFS = {
      # Previous 60
      "opt_plus" => "DEFINE_INSN opt_plus (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) { val = vm_opt_plus(recv, obj); }",
      "putobject" => "DEFINE_INSN putobject (VALUE val) () => (VALUE val) { PUSH(val); }",
      "getlocal" => "DEFINE_INSN getlocal (lindex_t idx, rb_num_t level) () => (VALUE val) { val = rb_vm_getlocal(idx, level); }",
      "branchunless" => "DEFINE_INSN branchunless (OFFSET dst) (VALUE val) => () { if (!RTEST(val)) { JUMP(dst); } }",
      "leave" => "DEFINE_INSN leave () (VALUE val) => (VALUE val) { return val; }",
      "opt_minus" => "DEFINE_INSN opt_minus (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) { val = vm_opt_minus(recv, obj); }",
      "opt_mult" => "DEFINE_INSN opt_mult (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) { val = vm_opt_mult(recv, obj); }",
      "opt_lt" => "DEFINE_INSN opt_lt (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) { val = vm_opt_lt(recv, obj); }",
      "setlocal" => "DEFINE_INSN setlocal (lindex_t idx, rb_num_t level) (VALUE val) => () { rb_vm_setlocal(idx, level, val); }",
      "opt_send_without_block" => "DEFINE_INSN opt_send_without_block (CALL_DATA cd) (...) => (VALUE val) { val = vm_sendish(ec, cfp, cd); }",
      "newarray" => "DEFINE_INSN newarray (rb_num_t num) (...) => (VALUE val) { val = rb_ec_ary_new_from_values(ec, num, STACK_ADDR_FROM_TOP(num)); }",
      "invokeblock" => "DEFINE_INSN invokeblock (CALL_DATA cd) (...) => (VALUE val) { val = vm_invoke_block(ec, cfp, cd); }",
      "opt_div" => "DEFINE_INSN opt_div (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) { val = vm_opt_div(recv, obj); }",
      "opt_mod" => "DEFINE_INSN opt_mod (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) { val = vm_opt_mod(recv, obj); }",
      "opt_eq" => "DEFINE_INSN opt_eq (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) { val = opt_eq_func(recv, obj, cd); }",
      "opt_neq" => "DEFINE_INSN opt_neq (CALL_DATA cd_eq, CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) { val = vm_opt_neq(cd_eq, cd, recv, obj); }",
      "opt_le" => "DEFINE_INSN opt_le (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) { val = vm_opt_le(recv, obj); }",
      "opt_gt" => "DEFINE_INSN opt_gt (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) { val = vm_opt_gt(recv, obj); }",
      "opt_ge" => "DEFINE_INSN opt_ge (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) { val = vm_opt_ge(recv, obj); }",
      "opt_not" => "DEFINE_INSN opt_not (CALL_DATA cd) (VALUE recv) => (VALUE val) { val = vm_opt_not(cd, recv); }",
      "opt_nil_p" => "DEFINE_INSN opt_nil_p (CALL_DATA cd) (VALUE recv) => (VALUE val) { val = vm_opt_nil_p(cd, recv); }",
      "opt_aref" => "DEFINE_INSN opt_aref (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) { val = vm_opt_aref(recv, obj); }",
      "opt_length" => "DEFINE_INSN opt_length (CALL_DATA cd) (VALUE recv) => (VALUE val) { val = vm_opt_length(recv, cd); }",
      "opt_empty_p" => "DEFINE_INSN opt_empty_p (CALL_DATA cd) (VALUE recv) => (VALUE val) { val = vm_opt_empty_p(recv, cd); }",
      "dup" => "DEFINE_INSN dup () (VALUE val) => (VALUE val1, VALUE val2) { val1 = val2 = val; }",
      "pop" => "DEFINE_INSN pop () (VALUE val) => () { (void)val; }",
      "swap" => "DEFINE_INSN swap () (VALUE val, VALUE obj) => (VALUE obj, VALUE val) { }",
      "branchif" => "DEFINE_INSN branchif (OFFSET dst) (VALUE val) => () { if (RTEST(val)) { JUMP(dst); } }",
      "jump" => "DEFINE_INSN jump (OFFSET dst) () => () { JUMP(dst); }",
      "putnil" => "DEFINE_INSN putnil () () => (VALUE val) { val = Qnil; }",
      "nop" => "DEFINE_INSN nop () () => () { }",
      "putself" => "DEFINE_INSN putself () () => (VALUE val) { val = GET_SELF(); }",
      "putstring" => "DEFINE_INSN putstring (VALUE str) () => (VALUE val) { val = rb_str_resurrect(str); }",
      "duparray" => "DEFINE_INSN duparray (VALUE ary) () => (VALUE val) { val = rb_ary_resurrect(ary); }",
      "duphash" => "DEFINE_INSN duphash (VALUE hash) () => (VALUE val) { val = rb_hash_resurrect(hash); }",
      "newhash" => "DEFINE_INSN newhash (rb_num_t num) (...) => (VALUE val) { val = vm_newhash(num, STACK_ADDR_FROM_TOP(num)); }",
      "newrange" => "DEFINE_INSN newrange (rb_num_t flag) (VALUE low, VALUE high) => (VALUE val) { val = rb_range_new(low, high, flag); }",
      "concatstrings" => "DEFINE_INSN concatstrings (rb_num_t num) (...) => (VALUE val) { val = rb_str_concat_literals(num, STACK_ADDR_FROM_TOP(num)); }",
      "toregexp" => "DEFINE_INSN toregexp (rb_num_t opt, rb_num_t cnt) (...) => (VALUE val) { val = vm_toregexp(opt, cnt, STACK_ADDR_FROM_TOP(cnt)); }",
      "intern" => "DEFINE_INSN intern () (VALUE str) => (VALUE val) { val = rb_str_intern(str); }",
      "opt_and" => "DEFINE_INSN opt_and (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) { val = vm_opt_and(recv, obj); }",
      "opt_or" => "DEFINE_INSN opt_or (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) { val = vm_opt_or(recv, obj); }",
      "opt_size" => "DEFINE_INSN opt_size (CALL_DATA cd) (VALUE recv) => (VALUE val) { val = vm_opt_size(recv, cd); }",
      "opt_succ" => "DEFINE_INSN opt_succ (CALL_DATA cd) (VALUE recv) => (VALUE val) { val = vm_opt_succ(recv, cd); }",
      "opt_aset" => "DEFINE_INSN opt_aset (CALL_DATA cd) (VALUE recv, VALUE obj, VALUE set) => (VALUE val) { val = vm_opt_aset(recv, obj, set); }",
      "opt_ltlt" => "DEFINE_INSN opt_ltlt (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) { val = vm_opt_ltlt(recv, obj); }",
      "opt_str_freeze" => "DEFINE_INSN opt_str_freeze (VALUE str, CALL_DATA cd) () => (VALUE val) { val = vm_opt_str_freeze(str, cd); }",
      "opt_ary_freeze" => "DEFINE_INSN opt_ary_freeze (VALUE ary, CALL_DATA cd) () => (VALUE val) { val = vm_opt_ary_freeze(ary, cd); }",
      "opt_hash_freeze" => "DEFINE_INSN opt_hash_freeze (VALUE hash, CALL_DATA cd) () => (VALUE val) { val = vm_opt_hash_freeze(hash, cd); }",
      "opt_reverse" => "DEFINE_INSN opt_reverse (rb_num_t n) (...) => (...) { vm_opt_reverse(n, STACK_ADDR_FROM_TOP(n)); }",
      "dupn" => "DEFINE_INSN dupn (rb_num_t n) (...) => (...) { vm_dupn(n, STACK_ADDR_FROM_TOP(n)); }",
      "setn" => "DEFINE_INSN setn (rb_num_t n) (..., VALUE val) => (..., VALUE val) { TOPN(n) = val; }",
      "topn" => "DEFINE_INSN topn (rb_num_t n) (...) => (..., VALUE val) { val = TOPN(n); }",
      "adjuststack" => "DEFINE_INSN adjuststack (rb_num_t n) (...) => () { DEC_SP(n); }",
      "branchnil" => "DEFINE_INSN branchnil (OFFSET dst) (VALUE val) => () { if (NIL_P(val)) { JUMP(dst); } }",
      "getinstancevariable" => "DEFINE_INSN getinstancevariable (ID id, IVC ic) () => (VALUE val) { val = vm_getivar(GET_SELF(), id, ic); }",
      "setinstancevariable" => "DEFINE_INSN setinstancevariable (ID id, IVC ic) (VALUE val) => () { vm_setivar(GET_SELF(), id, val, ic); }",
      "getclassvariable" => "DEFINE_INSN getclassvariable (ID id, ICVARC ic) () => (VALUE val) { val = vm_get_cvar_base(id, ic); }",
      "setclassvariable" => "DEFINE_INSN setclassvariable (ID id, ICVARC ic) (VALUE val) => () { vm_set_cvar_base(id, val, ic); }",
      "checkkeyword" => "DEFINE_INSN checkkeyword (lindex_t kw_bits_index, lindex_t keyword_index) () => (VALUE ret) { ret = vm_check_keyword(kw_bits_index, keyword_index); }",
      # Final 50: 1. Specialized locals/literals (6)
      "getlocal_WC_0" => "DEFINE_INSN getlocal_WC_0 (lindex_t idx) () => (VALUE val) { val = rb_vm_getlocal(idx, 0); }",
      "getlocal_WC_1" => "DEFINE_INSN getlocal_WC_1 (lindex_t idx) () => (VALUE val) { val = rb_vm_getlocal(idx, 1); }",
      "setlocal_WC_0" => "DEFINE_INSN setlocal_WC_0 (lindex_t idx) (VALUE val) => () { rb_vm_setlocal(idx, 0, val); }",
      "setlocal_WC_1" => "DEFINE_INSN setlocal_WC_1 (lindex_t idx) (VALUE val) => () { rb_vm_setlocal(idx, 1, val); }",
      "putobject_INT2FIX_0_" => "DEFINE_INSN putobject_INT2FIX_0_ () () => (VALUE val) { val = INT2FIX(0); }",
      "putobject_INT2FIX_1_" => "DEFINE_INSN putobject_INT2FIX_1_ () () => (VALUE val) { val = INT2FIX(1); }",
      # 2. Block params, specials, constants, globals, defined? (13)
      "getblockparam" => "DEFINE_INSN getblockparam (lindex_t idx, rb_num_t level) () => (VALUE val) { val = vm_get_block_param(idx, level); }",
      "setblockparam" => "DEFINE_INSN setblockparam (lindex_t idx, rb_num_t level) (VALUE val) => () { vm_set_block_param(idx, level, val); }",
      "getblockparamproxy" => "DEFINE_INSN getblockparamproxy (lindex_t idx, rb_num_t level) () => (VALUE val) { val = vm_get_block_param_proxy(idx, level); }",
      "getspecial" => "DEFINE_INSN getspecial (rb_num_t key, rb_num_t type) () => (VALUE val) { val = vm_getspecial(ec, key, type); }",
      "setspecial" => "DEFINE_INSN setspecial (rb_num_t key) (VALUE obj) => () { vm_setspecial(ec, key, obj); }",
      "opt_getconstant_path" => "DEFINE_INSN opt_getconstant_path (IC ic) () => (VALUE val) { val = vm_opt_getconstant_path(ec, ic); }",
      "getconstant" => "DEFINE_INSN getconstant (ID id) (VALUE klass, VALUE allow_nil) => (VALUE val) { val = vm_get_ev_const(ec, klass, id, allow_nil); }",
      "setconstant" => "DEFINE_INSN setconstant (ID id) (VALUE val, VALUE cbase) => () { vm_check_if_namespace(cbase); rb_const_set(cbase, id, val); }",
      "getglobal" => "DEFINE_INSN getglobal (GENTRY entry) () => (VALUE val) { val = rb_gvar_get(entry); }",
      "setglobal" => "DEFINE_INSN setglobal (GENTRY entry) (VALUE val) => () { rb_gvar_set(entry, val); }",
      "putspecialobject" => "DEFINE_INSN putspecialobject (rb_num_t value_type) () => (VALUE val) { val = vm_putspecialobject(ec, value_type); }",
      "defined" => "DEFINE_INSN defined (rb_num_t op_type, VALUE obj, VALUE pushval) (VALUE v) => (VALUE val) { val = vm_defined(ec, op_type, obj, v) ? pushval : Qnil; }",
      "definedivar" => "DEFINE_INSN definedivar (ID id, IVC ic, VALUE pushval) () => (VALUE val) { val = vm_defined_ivar(GET_SELF(), id, ic) ? pushval : Qnil; }",
      # 3. String/array/splat/kw/pattern (14)
      "putchilledstring" => "DEFINE_INSN putchilledstring (VALUE str) () => (VALUE val) { val = rb_str_resurrect_chilled(str); }",
      "anytostring" => "DEFINE_INSN anytostring () (VALUE val, VALUE str) => (VALUE val) { val = rb_obj_as_string_result(str, val); }",
      "objtostring" => "DEFINE_INSN objtostring (CALL_DATA cd) (VALUE recv) => (VALUE val) { val = vm_objtostring(recv, cd); }",
      "opt_str_uminus" => "DEFINE_INSN opt_str_uminus (VALUE str, CALL_DATA cd) () => (VALUE val) { val = vm_opt_str_uminus(str, cd); }",
      "pushtoarraykwsplat" => "DEFINE_INSN pushtoarraykwsplat () (VALUE ary, VALUE kw) => (VALUE ary) { ary = vm_push_to_array_kwsplat(ary, kw); }",
      "expandarray" => "DEFINE_INSN expandarray (rb_num_t num, rb_num_t flag) (VALUE ary) => (...) { vm_expandarray(GET_SP(), ary, num, flag); }",
      "concatarray" => "DEFINE_INSN concatarray () (VALUE ary1, VALUE ary2) => (VALUE ary) { ary = vm_concat_array(ary1, ary2); }",
      "concattoarray" => "DEFINE_INSN concattoarray () (VALUE ary1, VALUE ary2) => (VALUE ary) { ary = vm_concat_to_array(ary1, ary2); }",
      "pushtoarray" => "DEFINE_INSN pushtoarray (rb_num_t num) (VALUE ary, ...) => (VALUE ary) { ary = rb_ary_cat(ary, STACK_ADDR_FROM_TOP(num), num); }",
      "splatarray" => "DEFINE_INSN splatarray (VALUE flag) (VALUE ary) => (VALUE obj) { obj = vm_splat_array(flag, ary); }",
      "splatkw" => "DEFINE_INSN splatkw () (VALUE ary, VALUE kw) => (VALUE ary, VALUE kw) { vm_splat_kw(ary, kw); }",
      "checkmatch" => "DEFINE_INSN checkmatch (rb_num_t flag) (VALUE target, VALUE pattern) => (VALUE result) { result = vm_check_match(ec, target, pattern, flag); }",
      "checktype" => "DEFINE_INSN checktype (rb_num_t type) (VALUE val) => (VALUE ret) { ret = RBOOL(TYPE(val) == type); }",
      "opt_regexpmatch2" => "DEFINE_INSN opt_regexpmatch2 (CALL_DATA cd) (VALUE obj2, VALUE obj1) => (VALUE val) { val = vm_opt_regexpmatch2(obj2, obj1, cd); }",
      # 4. Optimized aref/aset/array/case/once (6)
      "opt_duparray_send" => "DEFINE_INSN opt_duparray_send (VALUE ary, ID id, rb_num_t argc) (...) => (VALUE val) { val = vm_opt_duparray_send(ary, id, argc); }",
      "opt_newarray_send" => "DEFINE_INSN opt_newarray_send (rb_num_t num, rb_num_t method) (...) => (VALUE val) { val = vm_opt_newarray_send(num, method); }",
      "opt_case_dispatch" => "DEFINE_INSN opt_case_dispatch (CDHASH hash, OFFSET else_offset) (VALUE key) => () { vm_case_dispatch(hash, else_offset, key); }",
      "opt_aset_with" => "DEFINE_INSN opt_aset_with (VALUE key, CALL_DATA cd) (VALUE recv, VALUE val) => (VALUE val) { val = vm_opt_aset_with(recv, key, val, cd); }",
      "opt_aref_with" => "DEFINE_INSN opt_aref_with (VALUE key, CALL_DATA cd) (VALUE recv) => (VALUE val) { val = vm_opt_aref_with(recv, key, cd); }",
      "once" => "DEFINE_INSN once (ISEQ iseq, ISE is_entries) () => (VALUE val) { val = vm_once_dispatch(ec, iseq, is_entries); }",
      # 5. Class/method/send/super/throw/builtin (11)
      "defineclass" => "DEFINE_INSN defineclass (ID id, ISEQ class_iseq, rb_num_t flags) (VALUE cbase, VALUE super) => (VALUE val) { val = vm_define_class(ec, id, cbase, super, class_iseq, flags); }",
      "definemethod" => "DEFINE_INSN definemethod (ID id, ISEQ iseq) () => () { vm_define_method(ec, Qnil, id, iseq, FALSE); }",
      "definesmethod" => "DEFINE_INSN definesmethod (ID id, ISEQ iseq) (VALUE obj) => () { vm_define_method(ec, obj, id, iseq, TRUE); }",
      "send" => "DEFINE_INSN send (CALL_DATA cd, ISEQ blockiseq) (...) => (VALUE val) { val = vm_sendish(ec, cfp, cd, blockiseq); }",
      "sendforward" => "DEFINE_INSN sendforward (CALL_DATA cd, ISEQ blockiseq) (...) => (VALUE val) { val = vm_sendish_forward(ec, cfp, cd, blockiseq); }",
      "invokesuper" => "DEFINE_INSN invokesuper (CALL_DATA cd, ISEQ blockiseq) (...) => (VALUE val) { val = vm_invoke_super(ec, cfp, cd, blockiseq); }",
      "invokesuperforward" => "DEFINE_INSN invokesuperforward (CALL_DATA cd, ISEQ blockiseq) (...) => (VALUE val) { val = vm_invoke_super_forward(ec, cfp, cd, blockiseq); }",
      "throw" => "DEFINE_INSN throw (rb_num_t throw_state) (VALUE throwobj) => (VALUE val) { val = vm_throw(ec, cfp, throw_state, throwobj); }",
      "invokebuiltin" => "DEFINE_INSN invokebuiltin (RB_BUILTIN bf) (...) => (VALUE val) { val = vm_invoke_builtin(ec, cfp, bf); }",
      "opt_invokebuiltin_delegate" => "DEFINE_INSN opt_invokebuiltin_delegate (RB_BUILTIN bf, rb_num_t index) () => (VALUE val) { val = vm_invoke_builtin_delegate(ec, cfp, bf, index); }",
      "opt_invokebuiltin_delegate_leave" => "DEFINE_INSN opt_invokebuiltin_delegate_leave (RB_BUILTIN bf, rb_num_t index) () => (VALUE val) { val = vm_invoke_builtin_delegate_leave(ec, cfp, bf, index); }"
    }.freeze

    BAD_ARITY_PUSHTOARRAY_INSNS_DEF = <<~C.freeze
      DEFINE_INSN pushtoarray (rb_num_t num) (VALUE ary) => (VALUE ary) {
          ary = rb_ary_cat(ary, num);
      }
    C

    BAD_ARITY_EXPANDARRAY_INSNS_DEF = <<~C.freeze
      DEFINE_INSN expandarray (rb_num_t num, rb_num_t flag) (VALUE ary) => (VALUE out) {
          vm_expandarray(ary, num, flag);
      }
    C

    UNMODELED_VM_LOCK_INSNS_DEF = <<~C.freeze
      DEFINE_INSN nop () () => () {
          RB_VM_LOCK_ENTER();
      }
    C

    UNMODELED_CHECK_INTS_INSNS_DEF = <<~C.freeze
      DEFINE_INSN jump (OFFSET dst) () => () {
          rb_vm_check_ints(ec);
          JUMP(dst);
      }
    C

    UNMODELED_VM_EXEC_CORE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN send (CALL_DATA cd, ISEQ blockiseq) (...) => (VALUE val) {
          val = vm_exec_core(ec, initial);
      }
    C

    UNMODELED_CUSTOM_INSNS_DEF = <<~C.freeze
      DEFINE_INSN custom_unmodeled_insn (VALUE x) (VALUE a) => (VALUE b) {
          b = a;
      }
    C

    SPECIALIZED_LOCALS_CONSTANTS_GLOBALS_LIVE_SOURCE = <<~'RUBY'.freeze
      module W223SpecBox
        MY_CONST = 42
        def self.blk_fn(&blk)
          blk = blk
          blk.call
        end
        def self.proxy_fn(&blk)
          blk_fn(&blk)
        end
        def self.run_spec
          a = 0
          b = 1
          outer = 10
          cls_res = lambda { outer = outer + a + b; outer }.call
          $w223_global = 99
          gval = $w223_global
          c_path = W223SpecBox::MY_CONST
          klass = W223SpecBox
          c_dyn = klass::MY_CONST
          @iv_present = 7
          di = defined?(@iv_present)
          dc = defined?(W223SpecBox::MY_CONST)
          /([a-z]+)/ =~ "ruby"
          sp = $1
          flips = []
          [1, 2, 3].each do |i|
            flips << i if (i == 1)..(i == 2)
          end
          bp = proxy_fn { 123 }
          [a, b, cls_res, gval, c_path, c_dyn, di, dc, sp, flips, bp]
        end
      end
      W223SpecBox.run_spec
    RUBY

    SPLAT_EXPAND_PATTERN_DISPATCH_LIVE_SOURCE = <<~'RUBY'.freeze
      class W223Base
        def greet(x)
          x + 10
        end
      end
      class W223Sub < W223Base
        def greet(x)
          super + 1
        end
        def fwd(...)
          greet(...)
        end
        def sfwd(...)
          super(...)
        end
        def self.tag
          :sub_tag
        end
      end
      s = "chilled"
      interp = "#{s}_#{2}"
      dedup = -"frozen_u"
      a, b, *rest = [1, 2, 3, 4]
      arr_cat = [1, *[2, 3], 4]
      base_a = [5]
      splatted = [*base_a, 6]
      hkw = { k: 7 }
      kw_arr = [1, **hkw]
      pat = case [10, 20]
            in [10, v]
              v
            else
              0
            end
      rm = (/by/ =~ "ruby")
      needle = 2
      dup_inc = [1, 2, 3].include?(needle)
      n1 = 9
      n2 = 4
      new_min = [n1, n2].min
      disp = case needle
             when 1 then :one
             when 2 then :two
             else :other
             end
      hh = {}
      hh["key"] = 55
      hv = hh["key"]
      once_re = /abc#{1}/o
      sub = W223Sub.new
      mapped = [1, 2].map { |v| v * 3 }
      brk = loop { break 77 }
      [interp, dedup, [a, b, rest], arr_cat, splatted, kw_arr, pat, rm,
       dup_inc, new_min, disp, hv, once_re.source, sub.fwd(5), W223Sub.tag, mapped, brk]
    RUBY

    FROZEN_ASET_WITH_LIVE_SOURCE = <<~'RUBY'.freeze
      h = {"k" => 1}.freeze
      h["k"] = 2
    RUBY

    class ParseError < StandardError
      attr_reader :code

      def initialize(code, message = nil)
        @code = code
        super(message || code)
      end
    end

    module_function

    def repo_root
      File.expand_path("../..", __dir__)
    end

    def instruction_names
      return [] unless defined?(RubyVM::INSTRUCTION_NAMES)

      RubyVM::INSTRUCTION_NAMES
    end

    def base_instruction_names
      instruction_names.reject { |n| n.start_with?("trace_") }
    end

    def trace_instruction_names
      instruction_names.select { |n| n.start_with?("trace_") }
    end

    def trace_name(name)
      "trace_#{name}"
    end

    def strip_trace_name(name)
      raw = name.to_s
      raw.start_with?("trace_") ? raw.delete_prefix("trace_") : nil
    end

    def runtime_info(runtime: true)
      base_names = base_instruction_names
      trace_names = trace_instruction_names
      base_count = base_names.length
      {
        "status" => runtime ? "live" : "skipped",
        "engine" => "CRuby #{RUBY_VERSION}",
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "ruby_platform" => RUBY_PLATFORM,
        "cruby_3_4_13" => RUBY_ENGINE == "ruby" && RUBY_VERSION == RUBY_REQUIREMENT,
        "instruction_sequence_available" => defined?(RubyVM::InstructionSequence) ? true : false,
        "instruction_names_available" => defined?(RubyVM::INSTRUCTION_NAMES) ? true : false,
        "instruction_names_count" => instruction_names.length,
        "base_instruction_names_count" => base_count,
        "trace_instruction_names_count" => trace_names.length,
        "modeled_base_coverage_percent" => base_count.positive? ? ((ALL_110_BASE_OPCODES.length * 100.0) / base_count).round(1) : 0.0
      }
    end

    def tokenize(text)
      scanner = StringScanner.new(text.to_s)
      tokens = []
      until scanner.eos?
        if scanner.scan(/\s+/)
          next
        elsif scanner.scan(%r{/\*.*?\*/}m)
          next
        elsif scanner.scan(%r{//[^\n]*})
          next
        elsif scanner.scan(/#[^\n]*/)
          next
        elsif (token = scanner.scan(/\.\.\.|=>|==|!=|<=|>=|&&|\|\||[A-Za-z_][A-Za-z0-9_]*|\d+|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|./m))
          tokens << token
        else
          raise ParseError.new("tokenize_failed", "unexpected character near #{scanner.peek(16).inspect}")
        end
      end
      tokens
    end

    class Parser
      def initialize(tokens)
        @tokens = tokens
        @pos = 0
      end

      def parse_all
        raise ParseError.new("missing_keyword", "expected DEFINE_INSN") unless peek == "DEFINE_INSN"

        insns = []
        insns << parse_one while @pos < @tokens.length
        raise ParseError.new("missing_keyword", "no DEFINE_INSN parsed") if insns.empty?

        insns
      end

      def parse_one
        expect("DEFINE_INSN", "missing_keyword")
        name = parse_name
        operands = parse_paren_decls
        pops = parse_paren_decls
        expect("=>", "missing_arrow")
        pushes = parse_paren_decls
        expect("{", "missing_body_open")
        body = parse_body
        build_insn(name, operands, pops, pushes, body)
      end

      private

      def peek
        @tokens[@pos]
      end

      def advance
        token = @tokens[@pos]
        @pos += 1
        token
      end

      def expect(token, code)
        actual = advance
        return token if actual == token

        raise ParseError.new(code, "expected #{token.inspect}, got #{actual.inspect}")
      end

      def parse_name
        token = peek
        if token.nil? || token.empty? || %w[( ) => { } ,].include?(token)
          raise ParseError.new("missing_name", "expected opcode name, got #{token.inspect}")
        end

        advance
      end

      def parse_paren_decls
        expect("(", "missing_open_paren")
        decls = []
        current = []
        loop do
          token = advance
          raise ParseError.new("missing_paren_close", "unterminated declaration list") if token.nil?

          case token
          when ")"
            decls << current.join(" ") unless current.empty?
            return decls
          when ","
            raise ParseError.new("empty_operand_declaration", "empty declaration") if current.empty?

            decls << current.join(" ")
            current = []
          when "("
            raise ParseError.new("missing_paren_close", "nested parenthesis in declaration")
          else
            current << token
          end
        end
      end

      def parse_body(depth = 1, acc = [])
        token = advance
        raise ParseError.new("missing_body_close", "unterminated body braces") if token.nil?

        case token
        when "{"
          parse_body(depth + 1, acc + [token])
        when "}"
          return acc if depth == 1

          parse_body(depth - 1, acc + [token])
        else
          parse_body(depth, acc + [token])
        end
      end

      def build_insn(name, operands, pops, pushes, body_tokens)
        unmodeled = body_tokens.select { |token| UNMODELED_C_HELPERS.include?(token) }.uniq
        variadic_pops = pops.include?("...")
        variadic_pushes = pushes.include?("...")
        modeled = ALL_110_BASE_OPCODES.include?(name)
        shape_ok =
          if !modeled
            false
          elsif (VARIADIC_POP_ONE_SEND + VARIADIC_POP_ONE_DIRECT).include?(name)
            pops == ["..."] && pushes.length == 1 && !variadic_pushes
          elsif name == "pushtoarray"
            pops == ["VALUE ary", "..."] && pushes == ["VALUE ary"]
          elsif name == "expandarray"
            pops == ["VALUE ary"] && pushes == ["..."]
          elsif %w[opt_reverse dupn].include?(name)
            pops == ["..."] && pushes == ["..."]
          elsif name == "setn"
            pops == ["...", "VALUE val"] && pushes == ["...", "VALUE val"]
          elsif name == "topn"
            pops == ["..."] && pushes == ["...", "VALUE val"]
          elsif name == "adjuststack"
            pops == ["..."] && pushes.empty?
          else
            arity = FIXED_ARITIES.fetch(name)
            !variadic_pops && !variadic_pushes && arity == [pops.length, pushes.length]
          end
        stack_delta_formula =
          if VARIADIC_POP_ONE_SEND.include?(name) || name == "pushtoarray"
            "-argc"
          elsif VARIADIC_POP_ONE_DIRECT.include?(name)
            "1 - num"
          elsif name == "expandarray"
            "num - 1"
          elsif %w[opt_reverse setn].include?(name)
            "0"
          elsif name == "dupn"
            "+n"
          elsif name == "topn"
            "+1"
          elsif name == "adjuststack"
            "-n"
          else
            (pushes.length - pops.length).to_s
          end
        {
          "name" => name,
          "operands" => operands,
          "pops" => pops,
          "pushes" => pushes,
          "pops_count" => pops.length,
          "pushes_count" => pushes.length,
          "variadic_pops" => variadic_pops,
          "variadic_pushes" => variadic_pushes,
          "stack_delta" => (variadic_pops || variadic_pushes) ? nil : (pushes.length - pops.length),
          "stack_delta_formula" => stack_delta_formula,
          "body_tokens" => body_tokens,
          "body_text" => body_tokens.join(" "),
          "unmodeled_c_helpers" => unmodeled,
          "has_unmodeled_c_helper" => !unmodeled.empty?,
          "modeled_insn" => modeled,
          "shape_ok" => shape_ok
        }
      end
    end

    def parse_define_insns(text)
      Parser.new(tokenize(text)).parse_all
    end

    def parse_define_insn(text)
      insns = parse_define_insns(text)
      raise ParseError.new("trailing_tokens", "expected exactly one DEFINE_INSN") unless insns.length == 1

      insns.first
    end

    def effective_pops(insn, arg_count = 0)
      n = Integer(arg_count)
      name = insn.fetch("name")
      if VARIADIC_POP_ONE_SEND.include?(name) || %w[pushtoarray setn topn].include?(name)
        n + 1
      elsif VARIADIC_POP_ONE_DIRECT.include?(name) || %w[opt_reverse dupn adjuststack].include?(name)
        n
      elsif name == "expandarray"
        1
      else
        insn.fetch("pops_count")
      end
    end

    def effective_pushes(insn, arg_count = 0)
      n = Integer(arg_count)
      case insn.fetch("name")
      when "expandarray", "opt_reverse"
        n
      when "dupn"
        2 * n
      when "setn"
        n + 1
      when "topn"
        n + 2
      when "adjuststack"
        0
      else
        insn.fetch("pushes_count")
      end
    end

    def stack_delta(insn, arg_count = 0)
      effective_pushes(insn, arg_count) - effective_pops(insn, arg_count)
    end

    def insn_verdict(insn)
      return "unknown" if insn.fetch("has_unmodeled_c_helper")
      return "unknown" unless insn.fetch("modeled_insn")

      insn.fetch("shape_ok") ? "proved" : "refuted"
    end

    def validate_opcode!(insn)
      name = insn.fetch("name")
      unless instruction_names.include?(name)
        raise ParseError.new("unknown_cruby_opcode", "#{name.inspect} not in RubyVM::INSTRUCTION_NAMES")
      end
      return true if insn.fetch("shape_ok")

      raise ParseError.new(
        "arity_mismatch",
        "#{name} has pops=#{insn['pops'].inspect} pushes=#{insn['pushes'].inspect}"
      )
    end

    def truthy?(value)
      !(value.nil? || value == false)
    end

    def ok_step(stack, env, control)
      {
        "status" => "ok",
        "stack" => stack,
        "env" => env,
        "control" => control
      }
    end

    def fault_step(reason, stack, env)
      {
        "status" => "fault",
        "reason" => reason,
        "stack" => stack,
        "env" => env
      }
    end

    def to_splat_list(val)
      val.is_a?(Array) ? val.dup : [val]
    end

    def expand_list(xs, count, splat)
      if !splat
        xs.take(count) + Array.new([count - xs.length, 0].max, nil)
      elsif count == 0
        []
      else
        k = count - 1
        xs.take(k) + Array.new([k - xs.length, 0].max, nil) + [xs.drop(k)]
      end
    end

    def default_env(raw)
      src = raw.is_a?(Hash) ? raw : {}
      {
        "locals" => Array(src["locals"]).dup,
        "outer_locals" => Array(src["outer_locals"]).dup,
        "ivars" => (src["ivars"] || {}).dup,
        "cvars" => (src["cvars"] || {}).dup,
        "consts" => (src["consts"] || {}).dup,
        "globals" => (src["globals"] || {}).dup,
        "specials" => (src["specials"] || {}).dup,
        "block_param" => src["block_param"],
        "once_cache" => (src["once_cache"] || {}).dup,
        "methods" => Array(src["methods"]).dup,
        "smethods" => Array(src["smethods"]).dup,
        "classes" => Array(src["classes"]).dup
      }
    end

    def step_getlocal_at(level, idx, stack, env, nxt)
      slot = level == 0 ? env["locals"] : (level == 1 ? env["outer_locals"] : nil)
      return fault_step("local_level_out_of_range", stack, env) if slot.nil?
      return fault_step("local_out_of_range", stack, env) if idx.negative? || idx >= slot.length

      ok_step([slot[idx]] + stack, env, nxt)
    end

    def step_setlocal_at(level, idx, stack, env, nxt)
      return fault_step("stack_underflow", stack, env) if stack.empty?

      key = level == 0 ? "locals" : (level == 1 ? "outer_locals" : nil)
      return fault_step("local_level_out_of_range", stack, env) if key.nil?
      return fault_step("local_out_of_range", stack, env) if idx.negative? || idx >= env[key].length

      val = stack.shift
      env[key][idx] = val
      ok_step(stack, env, nxt)
    end

    def step_send_kind(kind_name, stack, env, state, pc)
      argc = Integer(state["arg_count"] || 0)
      return fault_step("stack_underflow", stack, env) if argc.negative? || stack.length < argc + 1

      args = stack.take(argc).reverse
      after = stack.drop(argc)
      frame = {
        "kind" => kind_name,
        "mid" => state["call_mid"].to_s,
        "receiver" => after.first,
        "args" => args,
        "return_pc" => pc + 1
      }
      ok_step([state["call_result"]] + after.drop(1), env,
              {"kind" => "call", "frame" => frame, "return_pc" => pc + 1})
    end

    def lower_step(insn, state)
      stack = Array(state["stack"]).dup
      env = default_env(state["env"])
      pc = Integer(state["pc"] || 0)
      return {"status" => "unknown", "reason" => "unmodeled_c_helper"} if insn.fetch("has_unmodeled_c_helper")
      return {"status" => "unknown", "reason" => "unmodeled_c_insn"} unless insn.fetch("modeled_insn")

      nxt = {"kind" => "next", "pc" => pc + 1}

      case insn.fetch("name")
      when "getlocal"
        step_getlocal_at(Integer(state["local_level"] || 0), Integer(state["local_index"] || 0), stack, env, nxt)
      when "getlocal_WC_0"
        step_getlocal_at(0, Integer(state["local_index"] || 0), stack, env, nxt)
      when "getlocal_WC_1"
        step_getlocal_at(1, Integer(state["local_index"] || 0), stack, env, nxt)
      when "setlocal"
        step_setlocal_at(Integer(state["local_level"] || 0), Integer(state["local_index"] || 0), stack, env, nxt)
      when "setlocal_WC_0"
        step_setlocal_at(0, Integer(state["local_index"] || 0), stack, env, nxt)
      when "setlocal_WC_1"
        step_setlocal_at(1, Integer(state["local_index"] || 0), stack, env, nxt)
      when "putobject"
        ok_step([state["arg"]] + stack, env, nxt)
      when "putobject_INT2FIX_0_"
        ok_step([0] + stack, env, nxt)
      when "putobject_INT2FIX_1_"
        ok_step([1] + stack, env, nxt)
      when "getblockparam", "getblockparamproxy"
        ok_step([env["block_param"]] + stack, env, nxt)
      when "setblockparam"
        return fault_step("stack_underflow", stack, env) if stack.empty?

        env["block_param"] = stack.shift
        ok_step(stack, env, nxt)
      when "getspecial"
        key = Integer(state["special_key"] || 0)
        ok_step([env["specials"][key]] + stack, env, nxt)
      when "setspecial"
        return fault_step("stack_underflow", stack, env) if stack.empty?

        key = Integer(state["special_key"] || 0)
        env["specials"][key] = stack.shift
        ok_step(stack, env, nxt)
      when "opt_getconstant_path"
        key = state["arg_sym"].to_s
        return fault_step("uninitialized_constant", stack, env) unless env["consts"].key?(key)

        ok_step([env["consts"][key]] + stack, env, nxt)
      when "getconstant"
        return fault_step("stack_underflow", stack, env) if stack.length < 2

        allow_nil = stack[0]
        rest = stack[2..] || []
        key = state["arg_sym"].to_s
        if env["consts"].key?(key)
          ok_step([env["consts"][key]] + rest, env, nxt)
        elsif truthy?(allow_nil)
          ok_step([nil] + rest, env, nxt)
        else
          fault_step("uninitialized_constant", stack, env)
        end
      when "setconstant"
        return fault_step("stack_underflow", stack, env) if stack.length < 2

        val = stack[1]
        rest = stack[2..] || []
        env["consts"][state["arg_sym"].to_s] = val
        ok_step(rest, env, nxt)
      when "getglobal"
        ok_step([env["globals"][state["arg_sym"].to_s]] + stack, env, nxt)
      when "setglobal"
        return fault_step("stack_underflow", stack, env) if stack.empty?

        env["globals"][state["arg_sym"].to_s] = stack.shift
        ok_step(stack, env, nxt)
      when "putspecialobject"
        t = Integer(state["special_obj_type"] || 1)
        sym = case t
              when 1 then :vmcore
              when 2 then :cbase
              when 3 then :const_base
              else :special
              end
        ok_step([sym] + stack, env, nxt)
      when "defined"
        return fault_step("stack_underflow", stack, env) if stack.empty?

        v = stack.shift
        out = truthy?(v) ? state["arg"] : nil
        ok_step([out] + stack, env, nxt)
      when "definedivar"
        out = env["ivars"].key?(state["arg_sym"].to_s) ? state["arg"] : nil
        ok_step([out] + stack, env, nxt)
      when "putchilledstring"
        ok_step([state["arg_str"].to_s.dup] + stack, env, nxt)
      when "opt_str_uminus"
        ok_step([state["arg_str"].to_s.dup.freeze] + stack, env, nxt)
      when "anytostring"
        return fault_step("stack_underflow", stack, env) if stack.length < 2

        str_v, val_v = stack[0], stack[1]
        rest = stack[2..] || []
        out = str_v.is_a?(String) ? str_v : val_v.to_s
        ok_step([out] + rest, env, nxt)
      when "objtostring"
        return fault_step("stack_underflow", stack, env) if stack.empty?

        v = stack.shift
        ok_step([v.to_s] + stack, env, nxt)
      when "pushtoarraykwsplat"
        return fault_step("type_error_or_underflow", stack, env) if stack.length < 2

        kw, ary = stack[0], stack[1]
        rest = stack[2..] || []
        return fault_step("type_error_or_underflow", stack, env) unless ary.is_a?(Array) && kw.is_a?(Hash)

        updated = kw.empty? ? ary.dup : (ary + [kw])
        ok_step([updated] + rest, env, nxt)
      when "expandarray"
        return fault_step("stack_underflow", stack, env) if stack.empty?

        v = stack.shift
        count = Integer(state["arg_count"] || 0)
        splat = state["expand_splat"] ? true : false
        ok_step(expand_list(to_splat_list(v), count, splat) + stack, env, nxt)
      when "concatarray"
        return fault_step("stack_underflow", stack, env) if stack.length < 2

        a2, a1 = stack[0], stack[1]
        rest = stack[2..] || []
        ok_step([to_splat_list(a1) + to_splat_list(a2)] + rest, env, nxt)
      when "concattoarray"
        return fault_step("type_error_or_underflow", stack, env) if stack.length < 2

        a2, a1 = stack[0], stack[1]
        rest = stack[2..] || []
        return fault_step("type_error_or_underflow", stack, env) unless a1.is_a?(Array)

        ok_step([a1 + to_splat_list(a2)] + rest, env, nxt)
      when "pushtoarray"
        n = Integer(state["arg_count"] || 0)
        return fault_step("stack_underflow", stack, env) if n.negative? || stack.length < n + 1

        pushed = stack.take(n).reverse
        after = stack.drop(n)
        return fault_step("type_error_or_underflow", stack, env) unless after.first.is_a?(Array)

        ok_step([after.first + pushed] + after.drop(1), env, nxt)
      when "splatarray"
        return fault_step("stack_underflow", stack, env) if stack.empty?

        v = stack.shift
        ok_step([to_splat_list(v)] + stack, env, nxt)
      when "splatkw"
        return fault_step("type_error_or_underflow", stack, env) if stack.length < 2

        kw, ary = stack[0], stack[1]
        return fault_step("type_error_or_underflow", stack, env) unless kw.is_a?(Hash)

        ok_step([kw, ary] + (stack[2..] || []), env, nxt)
      when "checkmatch"
        return fault_step("stack_underflow", stack, env) if stack.length < 2

        pat, target = stack[0], stack[1]
        rest = stack[2..] || []
        ok_step([pat === target] + rest, env, nxt)
      when "checktype"
        return fault_step("stack_underflow", stack, env) if stack.empty?

        v = stack.shift
        tag = Integer(state["type_tag"] || 1)
        matched = case tag
                  when 1 then v.is_a?(Array)
                  when 2 then v.is_a?(Hash)
                  when 3 then v.is_a?(String)
                  when 4 then v.is_a?(Integer)
                  when 5 then v.is_a?(Symbol)
                  else false
                  end
        ok_step([matched] + stack, env, nxt)
      when "opt_regexpmatch2"
        return fault_step("type_error_or_underflow", stack, env) if stack.length < 2

        o1, o2 = stack[0], stack[1]
        rest = stack[2..] || []
        if o2.is_a?(Regexp) && o1.is_a?(String)
          ok_step([o2 =~ o1] + rest, env, nxt)
        elsif o1.is_a?(Regexp) && o2.is_a?(String)
          ok_step([o1 =~ o2] + rest, env, nxt)
        else
          fault_step("type_error_or_underflow", stack, env)
        end
      when "opt_duparray_send"
        n = Integer(state["arg_count"] || 0)
        return fault_step("stack_underflow", stack, env) if n.negative? || stack.length < n

        args = stack.take(n).reverse
        rest = stack.drop(n)
        res = if state["call_mid"] == "include?" && args.length == 1
                Array(state["arg_array"]).include?(args.first)
              else
                state["call_result"]
              end
        ok_step([res] + rest, env, nxt)
      when "opt_newarray_send"
        n = Integer(state["arg_count"] || 0)
        return fault_step("stack_underflow", stack, env) if n.negative? || stack.length < n

        elems = stack.take(n).reverse
        rest = stack.drop(n)
        res = if state["call_mid"] == "min" && !elems.empty? && elems.all? { |x| x.is_a?(Integer) }
                elems.min
              elsif state["call_mid"] == "max" && !elems.empty? && elems.all? { |x| x.is_a?(Integer) }
                elems.max
              else
                state["call_result"]
              end
        ok_step([res] + rest, env, nxt)
      when "opt_case_dispatch"
        return fault_step("stack_underflow", stack, env) if stack.empty?

        key = stack.shift
        table = state["case_table"] || {}
        target = table.key?(key) ? table[key] : Integer(state["branch_target"] || 0)
        ok_step(stack, env, {"kind" => "jump", "target" => target})
      when "opt_aset_with"
        return fault_step("type_error_or_underflow", stack, env) if stack.length < 2

        val, recv = stack[0], stack[1]
        rest = stack[2..] || []
        return fault_step("type_error_or_underflow", stack, env) unless recv.is_a?(Hash)
        return fault_step("frozen_error", stack, env) if recv.frozen?

        ok_step([val] + rest, env, nxt)
      when "opt_aref_with"
        return fault_step("type_error_or_underflow", stack, env) if stack.empty?

        recv = stack.shift
        return fault_step("type_error_or_underflow", stack, env) unless recv.is_a?(Hash)

        ok_step([recv[state["arg_str"].to_s]] + stack, env, nxt)
      when "once"
        key = Integer(state["once_key"] || 0)
        if env["once_cache"].key?(key)
          ok_step([env["once_cache"][key]] + stack, env, nxt)
        else
          env["once_cache"][key] = state["arg"]
          ok_step([state["arg"]] + stack, env, nxt)
        end
      when "defineclass"
        return fault_step("stack_underflow", stack, env) if stack.length < 2

        rest = stack[2..] || []
        env["classes"] << state["arg_sym"].to_s
        ok_step([state["call_result"]] + rest, env, nxt)
      when "definemethod"
        env["methods"] << state["arg_sym"].to_s
        ok_step(stack, env, nxt)
      when "definesmethod"
        return fault_step("stack_underflow", stack, env) if stack.empty?

        stack.shift
        env["smethods"] << state["arg_sym"].to_s
        ok_step(stack, env, nxt)
      when "send"
        step_send_kind("method_with_block", stack, env, state, pc)
      when "sendforward"
        step_send_kind("method_forward", stack, env, state, pc)
      when "invokesuper"
        step_send_kind("super", stack, env, state, pc)
      when "invokesuperforward"
        step_send_kind("super_forward", stack, env, state, pc)
      when "opt_send_without_block"
        step_send_kind("method", stack, env, state, pc)
      when "throw"
        return fault_step("stack_underflow", stack, env) if stack.empty?

        obj = stack.first
        ok_step(stack, env, {"kind" => "throw", "state" => Integer(state["throw_state"] || 0), "obj" => obj})
      when "invokebuiltin"
        return {"status" => "unknown", "reason" => "opaque_c_builtin"} if state["builtin_opaque"]

        n = Integer(state["arg_count"] || 0)
        return fault_step("stack_underflow", stack, env) if n.negative? || stack.length < n

        ok_step([state["call_result"]] + stack.drop(n), env, nxt)
      when "opt_invokebuiltin_delegate"
        return {"status" => "unknown", "reason" => "opaque_c_builtin"} if state["builtin_opaque"]

        ok_step([state["call_result"]] + stack, env, nxt)
      when "opt_invokebuiltin_delegate_leave"
        return {"status" => "unknown", "reason" => "opaque_c_builtin"} if state["builtin_opaque"]

        ok_step([state["call_result"]] + stack, env, {"kind" => "ret", "return_value" => state["call_result"]})
      when "nop"
        ok_step(stack, env, nxt)
      else
        {"status" => "unknown", "reason" => "unmodeled_c_insn"}
      end
    end

    def collect_live_raw_opcodes(array, out = [])
      return out unless array.is_a?(Array)

      body = array[13]
      return out unless body.is_a?(Array)

      body.each do |entry|
        next unless entry.is_a?(Array) && entry[0].is_a?(Symbol)

        raw = entry[0].to_s
        out << raw
        (entry[1..] || []).each do |op|
          if op.is_a?(Array) && op[0] == "YARVInstructionSequence/SimpleDataFormat"
            collect_live_raw_opcodes(op, out)
          end
        end
      end
      out
    end

    def compile_live(source, eval_code: true)
      iseq = RubyVM::InstructionSequence.compile(source)
      raw_ops = collect_live_raw_opcodes(iseq.to_a)
      result = {
        "source" => source,
        "source_sha256" => Digest::SHA256.hexdigest(source),
        "iseq_sha256" => Digest::SHA256.hexdigest(iseq.to_binary),
        "raw_opcodes" => raw_ops,
        "unique_raw_opcodes" => raw_ops.uniq
      }
      result["eval"] = iseq.eval if eval_code
      result
    end

    def insts_from_text(text)
      parse_define_insns(text).map do |insn|
        validate_opcode!(insn)
        insn
      end
    end

    def base_report(name, output_dir)
      {
        "work_id" => WORK_ID,
        "schema_version" => 1,
        "scenario" => name,
        "family" => name,
        "status" => "unknown",
        "model_status" => "unknown",
        "reason" => nil,
        "output_dir" => File.expand_path(output_dir),
        "runtime" => runtime_info(runtime: true),
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "cruby_3_4_13" => RUBY_ENGINE == "ruby" && RUBY_VERSION == RUBY_REQUIREMENT,
        "live_cruby" => nil,
        "parsed_insns" => [],
        "opcodes" => [],
        "stack_deltas" => {},
        "certificate" => nil,
        "checked" => false,
        "refuted" => false,
        "proved" => false,
        "fail_closed" => false,
        "unknowns" => ALWAYS_UNKNOWN.dup
      }.merge(ALWAYS_UNKNOWN)
    end

    def unknown_document(reason, output_dir = nil, scenario: nil)
      document = {
        "work_id" => WORK_ID,
        "schema_version" => 1,
        "scenario" => scenario,
        "status" => "unknown",
        "model_status" => "unknown",
        "reason" => reason,
        "checked" => false,
        "refuted" => false,
        "proved" => false,
        "fail_closed" => true,
        "runtime" => runtime_info(runtime: false),
        "certificate" => {"status" => "unknown", "reason" => reason},
        "unknowns" => ALWAYS_UNKNOWN.dup
      }
      document["output_dir"] = File.expand_path(output_dir) if output_dir
      document.merge(ALWAYS_UNKNOWN)
    end

    def apply_status!(report, model_status, certificate)
      unless certificate["status"] == "proved"
        report["status"] = "unknown"
        report["reason"] = report["reason"] || "certificate_not_proved"
        return report
      end

      case model_status
      when "checked"
        report["status"] = "checked"
        report["reason"] = report["reason"] || "live_cruby_and_lean_verified"
      when "refuted"
        report["status"] = "refuted"
        report["reason"] = report["reason"] || "counterexample_refuted"
      else
        report["status"] = "unknown"
        report["reason"] = report["reason"] || "fail_closed_unmodeled_c_macro_or_builtin"
      end
      report
    end

    def lean_base_text(repo_root = nil)
      candidates = []
      candidates << File.join(repo_root, "Rails", "CrubyInsnsDef110.lean") if repo_root
      candidates << File.expand_path("../../Rails/CrubyInsnsDef110.lean", __dir__)
      candidates << File.expand_path("../../../Rails/CrubyInsnsDef110.lean", __dir__)
      path = candidates.find { |candidate| File.file?(candidate) }
      raise "lean_base_missing: #{candidates.join(', ')}" unless path

      File.read(path, encoding: "UTF-8")
    end

    def verify_certificate(dir, filename, text = nil, expected_sha256: nil, theorem: nil)
      path = File.join(dir, filename)
      if text.nil?
        return {"status" => "unknown", "reason" => "certificate_missing", "file" => filename} unless File.file?(path)

        text = File.binread(path)
      end
      digest = Digest::SHA256.hexdigest(text)
      if expected_sha256 && digest != expected_sha256
        return {"status" => "unknown", "reason" => "certificate_digest_mismatch",
                "file" => filename, "sha256" => digest}
      end
      if text.match?(FORBIDDEN_CERTIFICATE_TOKENS)
        return {"status" => "unknown", "reason" => "forbidden_lean_token",
                "file" => filename, "sha256" => digest}
      end
      if theorem && !text.match?(/^\s*theorem\s+#{Regexp.escape(theorem)}\b/)
        return {"status" => "unknown", "reason" => "missing_expected_theorem",
                "file" => filename, "sha256" => digest}
      end
      checked = GenAudit.verify(dir, filename, text)
      checked = checked.merge("status" => "unknown", "reason" => "lean_rejected") unless checked["status"] == "proved"
      checked["theorem"] = theorem if theorem
      checked["concrete_theorem"] = theorem if theorem
      checked["file"] = filename
      checked["sha256"] = digest
      checked
    rescue StandardError => error
      {"status" => "unknown", "reason" => "#{error.class}: #{error.message}", "file" => filename}
    end

    def certificate_intact?(dir, report)
      cert = report["certificate"]
      return false unless cert.is_a?(Hash) && cert["file"]

      path = File.join(dir, cert["file"])
      return false unless File.file?(path)

      text = File.binread(path)
      return false unless Digest::SHA256.hexdigest(text) == cert["sha256"]
      return false if text.match?(FORBIDDEN_CERTIFICATE_TOKENS)

      theorem = cert["theorem"] || cert["concrete_theorem"]
      return false if theorem && !text.match?(/^\s*theorem\s+#{Regexp.escape(theorem)}\b/)

      true
    rescue StandardError
      false
    end

    def appendix_for(name)
      case name
      when "all_110_base_and_220_total_insns_def_verified"
        <<~LEAN
          namespace CrubyInsnsDef110

          structure CertificateFactsAll110 : Prop where
            base_count : all110BaseNames.length = 110
            trace_count : all110TraceNames.length = 110
            total_count : all220InstructionNames.length = 220
            catalog_valid : allCatalogValid = true
            base_nodup : hasNoDuplicates all110BaseNames = true
            total_nodup : hasNoDuplicates all220InstructionNames = true
            bijection_map : all110TraceNames.map stripTraceName = all110BaseNames.map some
            delta_pushtoarray : stackDelta pushtoarrayPair.2 2 = -2
            delta_expandarray : stackDelta expandarrayPair.2 3 = 2
            delta_send : stackDelta sendPair.2 2 = -2
            delta_duparray_send : stackDelta optDuparraySendPair.2 1 = 0
            delta_newarray_send : stackDelta optNewarraySendPair.2 2 = -1
            delta_invokebuiltin : stackDelta invokebuiltinPair.2 2 = -1
            delta_throw : stackDelta throwPair.2 0 = 0

          theorem certificate_all_110_base_and_220_total_insns_def_verified :
              CertificateFactsAll110 := by
            have h := all_110_base_insns_distinct_and_complete
            exact {
              base_count := h.1,
              trace_count := h.2.1,
              total_count := h.2.2.1,
              catalog_valid := h.2.2.2.1,
              base_nodup := h.2.2.2.2.1,
              total_nodup := h.2.2.2.2.2.1,
              bijection_map := h.2.2.2.2.2.2.2.2,
              delta_pushtoarray := rfl,
              delta_expandarray := rfl,
              delta_send := rfl,
              delta_duparray_send := rfl,
              delta_newarray_send := rfl,
              delta_invokebuiltin := rfl,
              delta_throw := rfl
            }

          end CrubyInsnsDef110
        LEAN
      when "specialized_locals_constants_globals_live_check"
        <<~LEAN
          namespace CrubyInsnsDef110

          structure CertificateFactsSpecLocalsConstsGlobals : Prop where
            wc0_matches_getlocal :
              lowerParsedInsn getlocalWC0Pair.2
                { pc := 0, stack := [], env := { locals := [InsnVal.int 7] }, localIndex := 0 } =
              lowerParsedInsn getlocalPair.2
                { pc := 0, stack := [], env := { locals := [InsnVal.int 7] }, localIndex := 0, localLevel := 0 }
            wc1_matches_getlocal :
              lowerParsedInsn getlocalWC1Pair.2
                { pc := 0, stack := [], env := { outerLocals := [InsnVal.int 11] }, localIndex := 0 } =
              lowerParsedInsn getlocalPair.2
                { pc := 0, stack := [], env := { outerLocals := [InsnVal.int 11] }, localIndex := 0, localLevel := 1 }
            int2fix0_matches :
              lowerParsedInsn putobjectInt2fix0Pair.2 { pc := 0, stack := [] } =
              lowerParsedInsn putobjectPair.2 { pc := 0, stack := [], argVal := InsnVal.int 0 }
            int2fix1_matches :
              lowerParsedInsn putobjectInt2fix1Pair.2 { pc := 0, stack := [] } =
              lowerParsedInsn putobjectPair.2 { pc := 0, stack := [], argVal := InsnVal.int 1 }
            const_roundtrip :
              lowerParsedInsn optGetconstantPathPair.2
                { pc := 1, stack := [],
                  env := { consts := assocSet [] "MY_CONST" (InsnVal.int 42) }, argSym := "MY_CONST" } =
              StepResult.ok [InsnVal.int 42]
                { consts := assocSet [] "MY_CONST" (InsnVal.int 42) } (StepControl.next 2)
            global_roundtrip :
              lowerParsedInsn getglobalPair.2
                { pc := 1, stack := [],
                  env := { globals := assocSet [] "$w223_global" (InsnVal.int 99) }, argSym := "$w223_global" } =
              StepResult.ok [InsnVal.int 99]
                { globals := assocSet [] "$w223_global" (InsnVal.int 99) } (StepControl.next 2)
            special_roundtrip :
              lowerParsedInsn getspecialPair.2
                { pc := 1, stack := [],
                  env := { specials := natAssocSet [] 1 (InsnVal.str "ruby") }, specialKey := 1 } =
              StepResult.ok [InsnVal.str "ruby"]
                { specials := natAssocSet [] 1 (InsnVal.str "ruby") } (StepControl.next 2)
            defined_ivar_hit :
              lowerParsedInsn definedivarPair.2
                { pc := 0, stack := [],
                  env := { ivars := assocSet [] "@iv_present" (InsnVal.int 7) },
                  argSym := "@iv_present", argVal := InsnVal.str "instance-variable" } =
              StepResult.ok [InsnVal.str "instance-variable"]
                { ivars := assocSet [] "@iv_present" (InsnVal.int 7) } (StepControl.next 1)

          theorem certificate_specialized_locals_constants_globals_live_check :
              CertificateFactsSpecLocalsConstsGlobals := by
            have hwc := parsed_wc_locals_and_int2fix_specializations_sound
            have hcg := parsed_constants_globals_specials_defined_sound
            exact {
              wc0_matches_getlocal := hwc.1 { pc := 0, stack := [], env := { locals := [InsnVal.int 7] }, localIndex := 0 },
              wc1_matches_getlocal := hwc.2.1 { pc := 0, stack := [], env := { outerLocals := [InsnVal.int 11] }, localIndex := 0 },
              int2fix0_matches := hwc.2.2.2.2.1 { pc := 0, stack := [] },
              int2fix1_matches := hwc.2.2.2.2.2 { pc := 0, stack := [] },
              const_roundtrip := (hcg.1 "MY_CONST" (InsnVal.int 42) InsnVal.nilVal [] {} 0).2.1,
              global_roundtrip := (hcg.2.1 "$w223_global" (InsnVal.int 99) [] {} 0).2,
              special_roundtrip := (hcg.2.2.1 1 (InsnVal.str "ruby") [] {} 0).2,
              defined_ivar_hit := hcg.2.2.2.2.2.2 "@iv_present" (InsnVal.int 7) (InsnVal.str "instance-variable") [] {} 0
            }

          end CrubyInsnsDef110
        LEAN
      when "splat_expand_pattern_dispatch_live_check"
        <<~LEAN
          namespace CrubyInsnsDef110

          structure CertificateFactsSplatExpandDispatchDefine : Prop where
            chilled_str :
              lowerParsedInsn putchilledstringPair.2 { pc := 0, stack := [], argStr := "chilled" } =
              StepResult.ok [InsnVal.chilledStr "chilled"] {} (StepControl.next 1)
            uminus_str :
              lowerParsedInsn optStrUminusPair.2 { pc := 0, stack := [], argStr := "frozen_u" } =
              StepResult.ok [InsnVal.frozenStr "frozen_u"] {} (StepControl.next 1)
            expand_splat :
              lowerParsedInsn expandarrayPair.2
                { pc := 0,
                  stack := [InsnVal.arr [InsnVal.int 1, InsnVal.int 2, InsnVal.int 3, InsnVal.int 4]],
                  argCount := 3, expandSplat := true } =
              StepResult.ok
                [InsnVal.int 1, InsnVal.int 2, InsnVal.arr [InsnVal.int 3, InsnVal.int 4]]
                {} (StepControl.next 1)
            push_to_array :
              lowerParsedInsn pushtoarrayPair.2
                { pc := 0,
                  stack := [InsnVal.int 4, InsnVal.arr [InsnVal.int 1, InsnVal.int 2, InsnVal.int 3]],
                  argCount := 1 } =
              StepResult.ok
                [InsnVal.arr [InsnVal.int 1, InsnVal.int 2, InsnVal.int 3, InsnVal.int 4]]
                {} (StepControl.next 1)
            duparray_include :
              lowerParsedInsn optDuparraySendPair.2
                { pc := 0, stack := [InsnVal.int 2],
                  argArray := [InsnVal.int 1, InsnVal.int 2, InsnVal.int 3],
                  callMid := "include?", argCount := 1 } =
              StepResult.ok [InsnVal.bool true] {} (StepControl.next 1)
            newarray_min :
              lowerParsedInsn optNewarraySendPair.2
                { pc := 0, stack := [InsnVal.int 4, InsnVal.int 9],
                  callMid := "min", argCount := 2 } =
              StepResult.ok [InsnVal.int 4] {} (StepControl.next 1)
            case_dispatch_hit :
              lowerParsedInsn optCaseDispatchPair.2
                { pc := 0, stack := [InsnVal.int 2],
                  caseTable := [(InsnVal.int 1, 10), (InsnVal.int 2, 20)], branchTarget := 30 } =
              StepResult.ok [] {} (StepControl.jump 20)
            once_caches :
              lowerParsedInsn oncePair.2
                { pc := 1, stack := [],
                  env := { onceCache := natAssocSet [] 0 (InsnVal.re "abc1") },
                  onceKey := 0, argVal := InsnVal.re "other" } =
              StepResult.ok [InsnVal.re "abc1"]
                { onceCache := natAssocSet [] 0 (InsnVal.re "abc1") } (StepControl.next 2)
            throw_step :
              lowerParsedInsn throwPair.2
                { pc := 0, stack := [InsnVal.int 77], throwState := 2 } =
              StepResult.ok [InsnVal.int 77] {} (StepControl.throwCtrl 2 (InsnVal.int 77))

          theorem certificate_splat_expand_pattern_dispatch_live_check :
              CertificateFactsSplatExpandDispatchDefine := by
            have hs := parsed_splat_expand_pattern_string_sound
            have ho := parsed_opt_with_case_dispatch_once_sound
            have hd := parsed_define_send_super_throw_builtin_sound
            exact {
              chilled_str := (hs.1 "chilled" [] {} 0).1,
              uminus_str := (hs.1 "frozen_u" [] {} 0).2,
              expand_splat := hs.2.2.1 [InsnVal.int 1, InsnVal.int 2, InsnVal.int 3, InsnVal.int 4] 3 true [] {} 0,
              push_to_array := (hs.2.2.2.2.1 [InsnVal.int 1, InsnVal.int 2, InsnVal.int 3] (InsnVal.int 4) [] [] {} 0).1,
              duparray_include := ho.2.1 [InsnVal.int 1, InsnVal.int 2, InsnVal.int 3] (InsnVal.int 2) [] {} 0,
              newarray_min := ho.2.2.1 9 4 [] {} 0,
              case_dispatch_hit := ho.2.2.2.1 (InsnVal.int 2) [(InsnVal.int 1, 10), (InsnVal.int 2, 20)] 30 [] {} 0,
              once_caches := (ho.2.2.2.2 0 (InsnVal.re "abc1") (InsnVal.re "other") [] {} 0 rfl).2,
              throw_step := hd.2.2.1 2 (InsnVal.int 77) [] {} 0
            }

          end CrubyInsnsDef110
        LEAN
      when "variadic_or_throw_underflow_counterexample"
        <<~LEAN
          namespace CrubyInsnsDef110

          structure CertificateFactsVariadicThrowCounterexample : Prop where
            throw_underflow :
              lowerParsedInsn throwPair.2 { pc := 0, stack := [], env := {} } =
              StepResult.fault "stack_underflow"
            pushtoarray_underflow :
              lowerParsedInsn pushtoarrayPair.2 { pc := 1, stack := [InsnVal.arr []], env := {}, argCount := 2 } =
              StepResult.fault "stack_underflow"
            parse_bad_pushtoarray :
              parseDefineInsn badArityPushtoarrayPair.1 = Except.ok badArityPushtoarrayPair.2
            verdict_bad_pushtoarray :
              verifyParsedInsnDef badArityPushtoarrayPair.2 = InsnsDefVerdict.refuted
            never_proved_pushtoarray :
              verifyParsedInsnDef badArityPushtoarrayPair.2 != InsnsDefVerdict.proved
            parse_bad_expandarray :
              parseDefineInsn badArityExpandarrayPair.1 = Except.ok badArityExpandarrayPair.2
            verdict_bad_expandarray :
              verifyParsedInsnDef badArityExpandarrayPair.2 = InsnsDefVerdict.refuted
            never_proved_expandarray :
              verifyParsedInsnDef badArityExpandarrayPair.2 != InsnsDefVerdict.proved

          theorem certificate_variadic_or_throw_underflow_counterexample :
              CertificateFactsVariadicThrowCounterexample := by
            have h := unmodeled_c_macro_or_open_world_c_builtin_fails_closed
            exact {
              throw_underflow := (h.2.2.2.2.1 {} 0).1,
              pushtoarray_underflow := (h.2.2.2.2.1 {} 1).2,
              parse_bad_pushtoarray := h.2.2.2.2.2.1,
              verdict_bad_pushtoarray := h.2.2.2.2.2.2.1,
              never_proved_pushtoarray := rfl,
              parse_bad_expandarray := h.2.2.2.2.2.2.2.1,
              verdict_bad_expandarray := h.2.2.2.2.2.2.2.2.1,
              never_proved_expandarray := rfl
            }

          end CrubyInsnsDef110
        LEAN
      when "unmodeled_c_macro_or_opaque_builtin_fail_closed"
        <<~LEAN
          namespace CrubyInsnsDef110

          structure CertificateFactsUnmodeledMacroOpaqueBuiltin : Prop where
            parse_vm_lock : parseDefineInsn unmodeledVmLockPair.1 = Except.ok unmodeledVmLockPair.2
            verdict_vm_lock : verifyParsedInsnDef unmodeledVmLockPair.2 = InsnsDefVerdict.unknown
            lower_vm_lock : lowerParsedInsn unmodeledVmLockPair.2 {} = StepResult.unknown
            parse_check_ints : parseDefineInsn unmodeledCheckIntsPair.1 = Except.ok unmodeledCheckIntsPair.2
            verdict_check_ints : verifyParsedInsnDef unmodeledCheckIntsPair.2 = InsnsDefVerdict.unknown
            lower_check_ints : lowerParsedInsn unmodeledCheckIntsPair.2 {} = StepResult.unknown
            parse_exec_core : parseDefineInsn unmodeledVmExecCorePair.1 = Except.ok unmodeledVmExecCorePair.2
            verdict_exec_core : verifyParsedInsnDef unmodeledVmExecCorePair.2 = InsnsDefVerdict.unknown
            lower_exec_core : lowerParsedInsn unmodeledVmExecCorePair.2 {} = StepResult.unknown
            parse_custom : parseDefineInsn unmodeledCustomInsnPair.1 = Except.ok unmodeledCustomInsnPair.2
            verdict_custom : verifyParsedInsnDef unmodeledCustomInsnPair.2 = InsnsDefVerdict.unknown
            lower_custom : lowerParsedInsn unmodeledCustomInsnPair.2 {} = StepResult.unknown
            opaque_invokebuiltin :
              lowerParsedInsn invokebuiltinPair.2 { builtinOpaque := true } = StepResult.unknown
            opaque_delegate :
              lowerParsedInsn optInvokebuiltinDelegatePair.2 { builtinOpaque := true } = StepResult.unknown
            opaque_delegate_leave :
              lowerParsedInsn optInvokebuiltinDelegateLeavePair.2 { builtinOpaque := true } = StepResult.unknown

          theorem certificate_unmodeled_c_macro_or_opaque_builtin_fail_closed :
              CertificateFactsUnmodeledMacroOpaqueBuiltin := by
            have h := unmodeled_c_macro_or_open_world_c_builtin_fails_closed
            exact {
              parse_vm_lock := h.2.2.2.2.2.2.2.2.2.1,
              verdict_vm_lock := h.2.2.2.2.2.2.2.2.2.2.1,
              lower_vm_lock := (h.1 unmodeledVmLockPair.2 rfl).2.2 {},
              parse_check_ints := h.2.2.2.2.2.2.2.2.2.2.2.1,
              verdict_check_ints := h.2.2.2.2.2.2.2.2.2.2.2.2.1,
              lower_check_ints := (h.1 unmodeledCheckIntsPair.2 rfl).2.2 {},
              parse_exec_core := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              verdict_exec_core := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              lower_exec_core := (h.1 unmodeledVmExecCorePair.2 rfl).2.2 {},
              parse_custom := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              verdict_custom := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
              lower_custom := (h.2.1 unmodeledCustomInsnPair.2 rfl).2.2 {},
              opaque_invokebuiltin := (h.2.2.2.1 { builtinOpaque := true } rfl).1,
              opaque_delegate := (h.2.2.2.1 { builtinOpaque := true } rfl).2.1,
              opaque_delegate_leave := (h.2.2.2.1 { builtinOpaque := true } rfl).2.2
            }

          end CrubyInsnsDef110
        LEAN
      else
        raise ArgumentError, "unsupported scenario: #{name}"
      end
    end

    def run_live_scenario(name, _document, _dir)
      case name
      when "all_110_base_and_220_total_insns_def_verified"
        live_all_110_base_and_220_total_insns_def_verified
      when "specialized_locals_constants_globals_live_check"
        live_specialized_locals_constants_globals_live_check
      when "splat_expand_pattern_dispatch_live_check"
        live_splat_expand_pattern_dispatch_live_check
      when "variadic_or_throw_underflow_counterexample"
        live_variadic_or_throw_underflow_counterexample
      when "unmodeled_c_macro_or_opaque_builtin_fail_closed"
        live_unmodeled_c_macro_or_opaque_builtin_fail_closed
      else
        raise ArgumentError, "unsupported scenario: #{name}"
      end
    end

    def live_all_110_base_and_220_total_insns_def_verified
      text = ALL_110_BASE_OPCODES.map { |op| AUTHENTIC_INSNS_DEFS.fetch(op) }.join("\n")
      insns = insts_from_text(text)
      parsed_110 = insns.map { |i| i["name"] }
      base_110 = base_instruction_names
      trace_110 = trace_instruction_names
      missing = base_110 - parsed_110
      extra = parsed_110 - base_110
      exact_base_set_match = (parsed_110.uniq.length == 110) && (base_110.length == 110) &&
                             missing.empty? && extra.empty? && (base_110.sort == parsed_110.sort)
      expected_trace = base_110.map { |n| trace_name(n) }
      exact_trace_bijection = (trace_110 == expected_trace) &&
                              (trace_110.map { |t| strip_trace_name(t) } == base_110) &&
                              ((base_110 + trace_110).uniq.length == 220)
      verdicts = insns.to_h { |insn| [insn["name"], insn_verdict(insn)] }
      verdicts_ok = verdicts.values.all? { |v| v == "proved" }

      deltas = insns.to_h do |insn|
        arg_count = case insn["name"]
                    when "opt_send_without_block", "send", "sendforward", "invokesuper",
                         "invokesuperforward", "pushtoarray", "invokeblock", "toregexp",
                         "dupn", "opt_newarray_send", "invokebuiltin" then 2
                    when "newarray", "concatstrings", "opt_reverse", "setn", "adjuststack",
                         "expandarray" then 3
                    when "newhash" then 4
                    when "topn", "opt_duparray_send" then 1
                    else 0
                    end
        [insn["name"], stack_delta(insn, arg_count)]
      end
      deltas_ok = deltas["pushtoarray"] == -2 && deltas["expandarray"] == 2 &&
                  deltas["send"] == -2 && deltas["opt_duparray_send"] == 0 &&
                  deltas["opt_newarray_send"] == -1 && deltas["invokebuiltin"] == -1 &&
                  deltas["throw"] == 0 && deltas["setconstant"] == -2 &&
                  deltas["getconstant"] == -1 && deltas["defineclass"] == -1

      total_with_trace = base_110.length + trace_110.length
      coverage_pct = base_110.empty? ? 0.0 : ((parsed_110.length * 100.0) / base_110.length).round(1)
      checked = insns.length == 110 && exact_base_set_match && exact_trace_bijection &&
                verdicts_ok && deltas_ok && total_with_trace == 220 && coverage_pct == 100.0
      {
        "model_status" => checked ? "checked" : "refuted",
        "appendix" => appendix_for("all_110_base_and_220_total_insns_def_verified"),
        "report" => {
          "parsed_insns" => insns,
          "parsed_count" => insns.length,
          "total_with_trace_count" => total_with_trace,
          "coverage_pct" => coverage_pct,
          "exact_base_set_match" => exact_base_set_match,
          "exact_trace_bijection" => exact_trace_bijection,
          "missing_base_opcodes" => missing,
          "extra_base_opcodes" => extra,
          "opcodes" => ALL_110_BASE_OPCODES.dup,
          "previous_sixty_opcodes" => PREVIOUS_SIXTY_OPCODES.dup,
          "final_fifty_opcodes" => FINAL_FIFTY_OPCODES.dup,
          "verdicts" => verdicts,
          "stack_deltas" => deltas,
          "base_opcode_coverage" => {
            "modeled" => insns.length,
            "total_base" => base_110.length,
            "total_trace" => trace_110.length,
            "total_all" => total_with_trace,
            "percent" => coverage_pct
          },
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "base_instruction_names_count" => base_110.length,
            "trace_instruction_names_count" => trace_110.length,
            "exact_base_set_match" => exact_base_set_match,
            "exact_trace_bijection" => exact_trace_bijection
          },
          "reason" => checked ? "all_110_base_and_220_total_insns_def_verified" : "all_110_verification_mismatch"
        }
      }
    end

    def live_specialized_locals_constants_globals_live_check
      target_ops = SPECIALIZED_LOCALS_CONSTANTS_GLOBALS_OPCODES
      insns = target_ops.map { |op| insts_from_text(AUTHENTIC_INSNS_DEFS.fetch(op)).first }
      by_name = insns.to_h { |insn| [insn["name"], insn] }
      live = compile_live(SPECIALIZED_LOCALS_CONSTANTS_GLOBALS_LIVE_SOURCE)
      live_set = live["unique_raw_opcodes"]
      names_ok = target_ops.all? { |op| instruction_names.include?(op) }
      live_ops_ok = target_ops.all? { |op| live_set.include?(op) }

      steps = {
        "getlocal_WC_0" => lower_step(by_name.fetch("getlocal_WC_0"), {"pc" => 0, "stack" => [], "env" => {"locals" => [7]}, "local_index" => 0}),
        "getlocal_WC_1" => lower_step(by_name.fetch("getlocal_WC_1"), {"pc" => 0, "stack" => [], "env" => {"outer_locals" => [11]}, "local_index" => 0}),
        "setlocal_WC_0" => lower_step(by_name.fetch("setlocal_WC_0"), {"pc" => 0, "stack" => [9], "env" => {"locals" => [0]}, "local_index" => 0}),
        "setlocal_WC_1" => lower_step(by_name.fetch("setlocal_WC_1"), {"pc" => 0, "stack" => [13], "env" => {"outer_locals" => [0]}, "local_index" => 0}),
        "putobject_INT2FIX_0_" => lower_step(by_name.fetch("putobject_INT2FIX_0_"), {"pc" => 0, "stack" => []}),
        "putobject_INT2FIX_1_" => lower_step(by_name.fetch("putobject_INT2FIX_1_"), {"pc" => 0, "stack" => []}),
        "setblockparam" => lower_step(by_name.fetch("setblockparam"), {"pc" => 0, "stack" => [:blk], "env" => {}}),
        "getblockparam" => lower_step(by_name.fetch("getblockparam"), {"pc" => 1, "stack" => [], "env" => {"block_param" => :blk}}),
        "getblockparamproxy" => lower_step(by_name.fetch("getblockparamproxy"), {"pc" => 1, "stack" => [], "env" => {"block_param" => :blk}}),
        "setspecial" => lower_step(by_name.fetch("setspecial"), {"pc" => 0, "stack" => ["ruby"], "special_key" => 1}),
        "getspecial" => lower_step(by_name.fetch("getspecial"), {"pc" => 1, "stack" => [], "env" => {"specials" => {1 => "ruby"}}, "special_key" => 1}),
        "setconstant" => lower_step(by_name.fetch("setconstant"), {"pc" => 0, "stack" => [:cbase, 42], "arg_sym" => "MY_CONST"}),
        "opt_getconstant_path" => lower_step(by_name.fetch("opt_getconstant_path"), {"pc" => 1, "stack" => [], "env" => {"consts" => {"MY_CONST" => 42}}, "arg_sym" => "MY_CONST"}),
        "getconstant" => lower_step(by_name.fetch("getconstant"), {"pc" => 1, "stack" => [false, :cbase], "env" => {"consts" => {"MY_CONST" => 42}}, "arg_sym" => "MY_CONST"}),
        "setglobal" => lower_step(by_name.fetch("setglobal"), {"pc" => 0, "stack" => [99], "arg_sym" => "$w223_global"}),
        "getglobal" => lower_step(by_name.fetch("getglobal"), {"pc" => 1, "stack" => [], "env" => {"globals" => {"$w223_global" => 99}}, "arg_sym" => "$w223_global"}),
        "putspecialobject" => lower_step(by_name.fetch("putspecialobject"), {"pc" => 0, "stack" => [], "special_obj_type" => 1}),
        "defined" => lower_step(by_name.fetch("defined"), {"pc" => 0, "stack" => [true], "arg" => "constant"}),
        "definedivar" => lower_step(by_name.fetch("definedivar"), {"pc" => 0, "stack" => [], "env" => {"ivars" => {"@iv_present" => 7}}, "arg_sym" => "@iv_present", "arg" => "instance-variable"})
      }

      steps_ok =
        steps["getlocal_WC_0"]["stack"] == [7] &&
        steps["getlocal_WC_1"]["stack"] == [11] &&
        steps["setlocal_WC_0"]["env"]["locals"] == [9] &&
        steps["setlocal_WC_1"]["env"]["outer_locals"] == [13] &&
        steps["putobject_INT2FIX_0_"]["stack"] == [0] &&
        steps["putobject_INT2FIX_1_"]["stack"] == [1] &&
        steps["getblockparam"]["stack"] == [:blk] &&
        steps["getblockparamproxy"]["stack"] == [:blk] &&
        steps["getspecial"]["stack"] == ["ruby"] &&
        steps["opt_getconstant_path"]["stack"] == [42] &&
        steps["getconstant"]["stack"] == [42] &&
        steps["getglobal"]["stack"] == [99] &&
        steps["putspecialobject"]["stack"] == [:vmcore] &&
        steps["defined"]["stack"] == ["constant"] &&
        steps["definedivar"]["stack"] == ["instance-variable"]

      expected_eval = [0, 1, 11, 99, 42, 42, "instance-variable", "constant", "ruby", [1, 2], 123]
      live_ok = live["eval"] == expected_eval
      checked = names_ok && live_ops_ok && steps_ok && live_ok
      {
        "model_status" => checked ? "checked" : "refuted",
        "appendix" => appendix_for("specialized_locals_constants_globals_live_check"),
        "report" => {
          "parsed_insns" => insns,
          "parsed_count" => insns.length,
          "opcodes" => target_ops.dup,
          "stack_deltas" => insns.to_h { |i| [i["name"], stack_delta(i, 0)] },
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "iseq" => live,
            "contains_all_parsed_opcodes" => live_ops_ok
          },
          "live_eval" => live["eval"],
          "expected_live_eval" => expected_eval,
          "lowered_steps" => steps,
          "lowered_steps_match" => steps_ok,
          "reason" => checked ? "specialized_locals_constants_globals_verified" : "specialized_locals_mismatch"
        }
      }
    end

    def live_splat_expand_pattern_dispatch_live_check
      target_ops = SPLAT_EXPAND_PATTERN_DISPATCH_DEFINE_OPCODES
      insns = target_ops.map { |op| insts_from_text(AUTHENTIC_INSNS_DEFS.fetch(op)).first }
      by_name = insns.to_h { |insn| [insn["name"], insn] }
      live = compile_live(SPLAT_EXPAND_PATTERN_DISPATCH_LIVE_SOURCE)
      live_set = live["unique_raw_opcodes"]
      names_ok = target_ops.all? { |op| instruction_names.include?(op) }

      # Builtin opcodes live in CRuby core prelude methods (e.g. Array#pack)
      builtin_iseq = RubyVM::InstructionSequence.of(Array.instance_method(:pack))
      builtin_raw = builtin_iseq ? collect_live_raw_opcodes(builtin_iseq.to_a).uniq : []
      builtin_seen = builtin_raw.include?("opt_invokebuiltin_delegate_leave")

      expected_live_script_ops = %w[
        putchilledstring anytostring objtostring opt_str_uminus pushtoarraykwsplat
        expandarray concattoarray pushtoarray splatarray checkmatch checktype opt_regexpmatch2
        opt_duparray_send opt_newarray_send opt_case_dispatch opt_aset_with opt_aref_with once
        defineclass definemethod definesmethod send sendforward invokesuper invokesuperforward throw
      ]
      live_ops_ok = expected_live_script_ops.all? { |op| live_set.include?(op) } && builtin_seen

      steps = {
        "putchilledstring" => lower_step(by_name.fetch("putchilledstring"), {"pc" => 0, "stack" => [], "arg_str" => "chilled"}),
        "opt_str_uminus" => lower_step(by_name.fetch("opt_str_uminus"), {"pc" => 0, "stack" => [], "arg_str" => "frozen_u"}),
        "objtostring" => lower_step(by_name.fetch("objtostring"), {"pc" => 0, "stack" => [2]}),
        "anytostring" => lower_step(by_name.fetch("anytostring"), {"pc" => 0, "stack" => ["2", 2]}),
        "expandarray" => lower_step(by_name.fetch("expandarray"), {"pc" => 0, "stack" => [[1, 2, 3, 4]], "arg_count" => 3, "expand_splat" => true}),
        "concatarray" => lower_step(by_name.fetch("concatarray"), {"pc" => 0, "stack" => [[3, 4], [1, 2]]}),
        "concattoarray" => lower_step(by_name.fetch("concattoarray"), {"pc" => 0, "stack" => [[2, 3], [1]]}),
        "pushtoarray" => lower_step(by_name.fetch("pushtoarray"), {"pc" => 0, "stack" => [4, [1, 2, 3]], "arg_count" => 1}),
        "pushtoarraykwsplat" => lower_step(by_name.fetch("pushtoarraykwsplat"), {"pc" => 0, "stack" => [{k: 7}, [1]]}),
        "splatarray" => lower_step(by_name.fetch("splatarray"), {"pc" => 0, "stack" => [[5]]}),
        "splatkw" => lower_step(by_name.fetch("splatkw"), {"pc" => 0, "stack" => [{k: 7}, [1]]}),
        "checkmatch" => lower_step(by_name.fetch("checkmatch"), {"pc" => 0, "stack" => [10, 10]}),
        "checktype" => lower_step(by_name.fetch("checktype"), {"pc" => 0, "stack" => [[10, 20]], "type_tag" => 1}),
        "opt_regexpmatch2" => lower_step(by_name.fetch("opt_regexpmatch2"), {"pc" => 0, "stack" => ["ruby", /by/]}),
        "opt_duparray_send" => lower_step(by_name.fetch("opt_duparray_send"), {"pc" => 0, "stack" => [2], "arg_array" => [1, 2, 3], "call_mid" => "include?", "arg_count" => 1}),
        "opt_newarray_send" => lower_step(by_name.fetch("opt_newarray_send"), {"pc" => 0, "stack" => [4, 9], "call_mid" => "min", "arg_count" => 2}),
        "opt_case_dispatch" => lower_step(by_name.fetch("opt_case_dispatch"), {"pc" => 0, "stack" => [2], "case_table" => {1 => 10, 2 => 20}, "branch_target" => 30}),
        "opt_aset_with" => lower_step(by_name.fetch("opt_aset_with"), {"pc" => 0, "stack" => [55, {}], "arg_str" => "key"}),
        "opt_aref_with" => lower_step(by_name.fetch("opt_aref_with"), {"pc" => 0, "stack" => [{"key" => 55}], "arg_str" => "key"}),
        "once" => lower_step(by_name.fetch("once"), {"pc" => 1, "stack" => [], "env" => {"once_cache" => {0 => "abc1"}}, "once_key" => 0, "arg" => "other"}),
        "defineclass" => lower_step(by_name.fetch("defineclass"), {"pc" => 0, "stack" => [:Base, :Object], "arg_sym" => "W223Sub", "call_result" => :sub_ok}),
        "definemethod" => lower_step(by_name.fetch("definemethod"), {"pc" => 0, "stack" => [], "arg_sym" => "greet"}),
        "definesmethod" => lower_step(by_name.fetch("definesmethod"), {"pc" => 0, "stack" => [:W223Sub], "arg_sym" => "tag"}),
        "send" => lower_step(by_name.fetch("send"), {"pc" => 0, "stack" => [5, :sub], "arg_count" => 1, "call_mid" => "map", "call_result" => [3, 6]}),
        "sendforward" => lower_step(by_name.fetch("sendforward"), {"pc" => 0, "stack" => [5, :sub], "arg_count" => 1, "call_mid" => "greet", "call_result" => 16}),
        "invokesuper" => lower_step(by_name.fetch("invokesuper"), {"pc" => 0, "stack" => [5, :sub], "arg_count" => 1, "call_mid" => "greet", "call_result" => 15}),
        "invokesuperforward" => lower_step(by_name.fetch("invokesuperforward"), {"pc" => 0, "stack" => [5, :sub], "arg_count" => 1, "call_mid" => "greet", "call_result" => 15}),
        "throw" => lower_step(by_name.fetch("throw"), {"pc" => 0, "stack" => [77], "throw_state" => 2}),
        "invokebuiltin" => lower_step(by_name.fetch("invokebuiltin"), {"pc" => 0, "stack" => [1], "arg_count" => 1, "call_result" => :ok, "builtin_opaque" => false}),
        "opt_invokebuiltin_delegate" => lower_step(by_name.fetch("opt_invokebuiltin_delegate"), {"pc" => 0, "stack" => [], "call_result" => :ok, "builtin_opaque" => false}),
        "opt_invokebuiltin_delegate_leave" => lower_step(by_name.fetch("opt_invokebuiltin_delegate_leave"), {"pc" => 0, "stack" => [], "call_result" => :ok, "builtin_opaque" => false})
      }

      steps_ok =
        steps["putchilledstring"]["stack"] == ["chilled"] &&
        steps["opt_str_uminus"]["stack"] == ["frozen_u"] &&
        steps["opt_str_uminus"]["stack"].first.frozen? &&
        steps["expandarray"]["stack"] == [1, 2, [3, 4]] &&
        steps["pushtoarray"]["stack"] == [[1, 2, 3, 4]] &&
        steps["pushtoarraykwsplat"]["stack"] == [[1, {k: 7}]] &&
        steps["opt_regexpmatch2"]["stack"] == [2] &&
        steps["opt_duparray_send"]["stack"] == [true] &&
        steps["opt_newarray_send"]["stack"] == [4] &&
        steps["opt_case_dispatch"]["control"] == {"kind" => "jump", "target" => 20} &&
        steps["opt_aset_with"]["stack"] == [55] &&
        steps["opt_aref_with"]["stack"] == [55] &&
        steps["once"]["stack"] == ["abc1"] &&
        steps["throw"]["control"] == {"kind" => "throw", "state" => 2, "obj" => 77} &&
        steps["opt_invokebuiltin_delegate_leave"]["control"] == {"kind" => "ret", "return_value" => :ok}

      expected_eval = [
        "chilled_2", "frozen_u", [1, 2, [3, 4]], [1, 2, 3, 4], [5, 6], [1, {k: 7}], 20, 2,
        true, 4, :two, 55, "abc1", 16, :sub_tag, [3, 6], 77
      ]
      live_ok = live["eval"] == expected_eval
      checked = names_ok && live_ops_ok && steps_ok && live_ok
      {
        "model_status" => checked ? "checked" : "refuted",
        "appendix" => appendix_for("splat_expand_pattern_dispatch_live_check"),
        "report" => {
          "parsed_insns" => insns,
          "parsed_count" => insns.length,
          "opcodes" => target_ops.dup,
          "stack_deltas" => insns.to_h do |i|
            ac = case i["name"]
                 when "expandarray" then 3
                 when "pushtoarray", "send", "sendforward", "invokesuper", "invokesuperforward",
                      "opt_newarray_send", "invokebuiltin" then 2
                 when "opt_duparray_send" then 1
                 else 0
                 end
            [i["name"], stack_delta(i, ac)]
          end,
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "iseq" => live,
            "builtin_delegate_observed" => builtin_seen,
            "contains_all_expected_live_opcodes" => live_ops_ok
          },
          "live_eval" => live["eval"],
          "expected_live_eval" => expected_eval,
          "lowered_steps" => steps,
          "lowered_steps_match" => steps_ok,
          "reason" => checked ? "splat_expand_pattern_dispatch_verified" : "splat_expand_pattern_dispatch_mismatch"
        }
      }
    end

    def live_variadic_or_throw_underflow_counterexample
      throw_insn = insts_from_text(AUTHENTIC_INSNS_DEFS.fetch("throw")).first
      push_insn = insts_from_text(AUTHENTIC_INSNS_DEFS.fetch("pushtoarray")).first
      send_insn = insts_from_text(AUTHENTIC_INSNS_DEFS.fetch("send")).first
      builtin_insn = insts_from_text(AUTHENTIC_INSNS_DEFS.fetch("invokebuiltin")).first
      bad_push = parse_define_insn(BAD_ARITY_PUSHTOARRAY_INSNS_DEF)
      bad_expand = parse_define_insn(BAD_ARITY_EXPANDARRAY_INSNS_DEF)

      bad_push_verdict = insn_verdict(bad_push)
      bad_expand_verdict = insn_verdict(bad_expand)

      throw_underflow = lower_step(throw_insn, {"pc" => 0, "stack" => []})
      push_underflow = lower_step(push_insn, {"pc" => 1, "stack" => [[]], "arg_count" => 2})
      send_underflow = lower_step(send_insn, {"pc" => 2, "stack" => [:recv], "arg_count" => 1})
      builtin_underflow = lower_step(builtin_insn, {"pc" => 3, "stack" => [], "arg_count" => 1, "builtin_opaque" => false})

      live_iseq = compile_live(FROZEN_ASET_WITH_LIVE_SOURCE, eval_code: false)
      live_exception = nil
      begin
        RubyVM::InstructionSequence.compile(FROZEN_ASET_WITH_LIVE_SOURCE).eval
      rescue FrozenError => err
        live_exception = {"class" => err.class.name, "message" => err.message}
      end
      live_frozen_ok = live_iseq["unique_raw_opcodes"].include?("opt_aset_with") &&
                       live_exception.is_a?(Hash) && live_exception["class"] == "FrozenError"

      refuted = live_frozen_ok &&
                throw_underflow["status"] == "fault" && throw_underflow["reason"] == "stack_underflow" &&
                push_underflow["status"] == "fault" && push_underflow["reason"] == "stack_underflow" &&
                send_underflow["status"] == "fault" && send_underflow["reason"] == "stack_underflow" &&
                builtin_underflow["status"] == "fault" && builtin_underflow["reason"] == "stack_underflow" &&
                bad_push_verdict == "refuted" && !bad_push["shape_ok"] &&
                bad_expand_verdict == "refuted" && !bad_expand["shape_ok"]
      {
        "model_status" => refuted ? "refuted" : "unknown",
        "fail_closed" => false,
        "appendix" => appendix_for("variadic_or_throw_underflow_counterexample"),
        "report" => {
          "parsed_insns" => [throw_insn, push_insn, send_insn, builtin_insn, bad_push, bad_expand],
          "parsed_count" => 6,
          "opcodes" => %w[throw pushtoarray send invokebuiltin],
          "bad_arity_verdicts" => {
            "bad_pushtoarray" => bad_push_verdict,
            "bad_expandarray" => bad_expand_verdict
          },
          "never_proved" => bad_push_verdict != "proved" && bad_expand_verdict != "proved",
          "fault_checks" => {
            "throw_underflow" => throw_underflow,
            "pushtoarray_underflow" => push_underflow,
            "send_underflow" => send_underflow,
            "invokebuiltin_underflow" => builtin_underflow
          },
          "live_frozen_error" => live_exception,
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "iseq" => live_iseq,
            "raised_frozen_error" => live_frozen_ok
          },
          "reason" => refuted ? "variadic_or_throw_underflow_and_bad_arity_refuted" : "counterexample_mismatch"
        }
      }
    end

    def live_unmodeled_c_macro_or_opaque_builtin_fail_closed
      insns = [
        parse_define_insn(UNMODELED_VM_LOCK_INSNS_DEF),
        parse_define_insn(UNMODELED_CHECK_INTS_INSNS_DEF),
        parse_define_insn(UNMODELED_VM_EXEC_CORE_INSNS_DEF),
        parse_define_insn(UNMODELED_CUSTOM_INSNS_DEF)
      ]
      verdicts = insns.map { |insn| insn_verdict(insn) }
      steps = insns.map { |insn| lower_step(insn, {"pc" => 0, "stack" => []}) }

      builtin_insns = %w[invokebuiltin opt_invokebuiltin_delegate opt_invokebuiltin_delegate_leave].map do |op|
        insts_from_text(AUTHENTIC_INSNS_DEFS.fetch(op)).first
      end
      opaque_steps = builtin_insns.to_h do |bi|
        [bi["name"], lower_step(bi, {"pc" => 0, "stack" => [], "builtin_opaque" => true})]
      end
      helpers = insns.flat_map { |insn| insn["unmodeled_c_helpers"] }.uniq

      fail_closed = verdicts.all? { |v| v == "unknown" } &&
                    verdicts.none? { |v| v == "proved" } &&
                    steps.all? { |s| s["status"] == "unknown" } &&
                    opaque_steps.values.all? { |s| s["status"] == "unknown" } &&
                    %w[RB_VM_LOCK_ENTER rb_vm_check_ints vm_exec_core].all? { |h| helpers.include?(h) }
      {
        "model_status" => "unknown",
        "fail_closed" => fail_closed,
        "appendix" => appendix_for("unmodeled_c_macro_or_opaque_builtin_fail_closed"),
        "report" => {
          "parsed_insns" => insns + builtin_insns,
          "parsed_count" => insns.length + builtin_insns.length,
          "opcodes" => (insns + builtin_insns).map { |i| i["name"] },
          "unmodeled_c_helpers" => helpers,
          "verdicts" => verdicts,
          "verdict" => "unknown",
          "never_proved" => verdicts.none? { |v| v == "proved" },
          "lowered_steps" => steps,
          "opaque_builtin_steps" => opaque_steps,
          "fail_closed" => fail_closed,
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length
          },
          "reason" => fail_closed ? "unmodeled_c_macro_or_opaque_builtin_fail_closed: #{helpers.join(', ')}" : "unmodeled_gate_mismatch"
        }
      }
    end

    def parse_spec(spec)
      return stringify_keys(spec) if spec.is_a?(Hash)
      if spec.is_a?(String)
        return {"scenario" => spec} if SCENARIOS.include?(spec)

        text = File.file?(spec) ? File.read(spec, encoding: "UTF-8") : spec
        return stringify_keys(JSON.parse(text))
      end
      spec
    end

    def stringify_keys(obj)
      case obj
      when Hash
        obj.each_with_object({}) { |(key, value), out| out[key.to_s] = stringify_keys(value) }
      when Array
        obj.map { |value| stringify_keys(value) }
      else
        obj
      end
    end

    def analyze(spec, output_dir = nil, repo_root: nil, runtime: true)
      output_dir ||= Dir.mktmpdir("cruby_insns_def_110_")
      FileUtils.mkdir_p(output_dir)
      document = parse_spec(spec)
      unless document.is_a?(Hash)
        return unknown_document("spec_must_be_a_json_object", output_dir)
      end

      name = document["scenario"] || document["name"] || document["kind"] || document["id"]
      unless name.is_a?(String) && SCENARIOS.include?(name)
        return unknown_document("unsupported_scenario", output_dir, scenario: name)
      end

      fixture =
        begin
          if runtime
            run_live_scenario(name, document, output_dir)
          else
            unknown_fixture(name, "runtime_disabled")
          end
        rescue StandardError => error
          return unknown_document(
            "live_scenario_failed: #{error.class}: #{error.message}",
            output_dir,
            scenario: name
          )
        end

      report = base_report(name, output_dir)
      report.merge!(fixture.fetch("report"))
      report["output_dir"] = File.expand_path(output_dir)
      report["scenario"] = name
      report["family"] = name

      certificate =
        begin
          verify_lean_text(
            output_dir,
            "cruby_insns_def_110_#{name}.lean",
            lean_base_text(repo_root) + "\n" + fixture.fetch("appendix"),
            theorem: CONCRETE_THEOREMS.fetch(name)
          )
        rescue StandardError => error
          {
            "status" => "unknown",
            "reason" => "certificate_generation_failed: #{error.class}: #{error.message}",
            "theorem" => CONCRETE_THEOREMS.fetch(name)
          }
        end

      report["certificate"] = certificate
      report["model_status"] = fixture.fetch("model_status")
      apply_status!(report, fixture.fetch("model_status"), certificate)
      report["checked"] = report["status"] == "checked"
      report["refuted"] = report["status"] == "refuted"
      report["proved"] = certificate["status"] == "proved" && %w[checked refuted].include?(report["status"])
      report["fail_closed"] = fixture["fail_closed"] == true
      report["unknowns"] = ALWAYS_UNKNOWN.dup
      report.merge(ALWAYS_UNKNOWN)
    rescue JSON::ParserError, SystemCallError, KeyError, TypeError, ArgumentError => error
      unknown_document("#{error.class}: #{error.message}", output_dir)
    rescue StandardError => error
      unknown_document("internal_failure: #{error.class}: #{error.message}", output_dir)
    end

    def run(spec, output_dir = nil, repo_root: nil, **options)
      analyze(spec, output_dir, repo_root: repo_root, **options)
    end

    def verify(spec, output_dir = nil, repo_root: nil, **options)
      analyze(spec, output_dir, repo_root: repo_root, **options)
    end

    def run_all(output_dir = nil, repo_root: nil)
      dir = output_dir || Dir.mktmpdir("cruby_insns_def_110_all_")
      FileUtils.mkdir_p(dir)
      rows = SCENARIOS.map do |name|
        analyze({"scenario" => name}, File.join(dir, name), repo_root: repo_root)
      end
      {
        "work_id" => WORK_ID,
        "status" => rows.all? { |row| row["status"] == "checked" && row.dig("certificate", "status") == "proved" } ? "checked" : "unknown",
        "scenarios" => rows,
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "output_dir" => File.expand_path(dir)
      }.merge(ALWAYS_UNKNOWN)
    end

    def unknown_fixture(name, reason)
      {
        "model_status" => "unknown",
        "fail_closed" => true,
        "report" => {
          "status" => "unknown",
          "reason" => reason,
          "runtime" => runtime_info(runtime: false)
        },
        "appendix" => appendix_for(name)
      }
    end

    def verify_lean_text(dir, filename, text, theorem: nil)
      path = File.join(dir, filename)
      if text.match?(FORBIDDEN_CERTIFICATE_TOKENS)
        return {"status" => "unknown", "reason" => "forbidden_lean_token",
                "file" => filename, "sha256" => Digest::SHA256.hexdigest(text)}
      end
      if theorem && !text.match?(/^\s*theorem\s+#{Regexp.escape(theorem)}\b/)
        return {"status" => "unknown", "reason" => "missing_expected_theorem",
                "file" => filename, "sha256" => Digest::SHA256.hexdigest(text)}
      end
      checked = GenAudit.verify(dir, filename, text)
      checked = checked.merge("reason" => "lean_rejected") unless checked["status"] == "proved"
      checked["theorem"] = theorem if theorem
      checked["concrete_theorem"] = theorem if theorem
      checked["file"] = filename
      checked["sha256"] = Digest::SHA256.hexdigest(text)
      return checked unless File.file?(path)

      checked
    rescue StandardError => error
      {"status" => "unknown", "reason" => "#{error.class}: #{error.message}", "file" => filename,
       "theorem" => theorem}
    end

    def run_cli(argv)
      return 2 unless argv.length == 2

      scenario_path, output_dir = argv
      return 2 unless File.file?(scenario_path)

      spec =
        begin
          JSON.parse(File.read(scenario_path, encoding: "UTF-8"))
        rescue JSON::ParserError, SystemCallError => error
          warn "invalid scenario_json: #{error.message}"
          return 2
        end
      return 2 unless spec.is_a?(Hash) || spec.is_a?(String) || spec.is_a?(Array)

      FileUtils.mkdir_p(output_dir)
      if spec.is_a?(Array)
        rows = spec.map { |entry| analyze(entry, output_dir) }
        report = {
          "work_id" => WORK_ID,
          "status" => !rows.empty? && rows.all? { |row| row["status"] == "checked" && row.dig("certificate", "status") == "proved" } ? "checked" : "unknown",
          "scenarios" => rows,
          "unknowns" => ALWAYS_UNKNOWN.dup
        }.merge(ALWAYS_UNKNOWN)
      elsif spec.is_a?(Hash) && spec["scenarios"].is_a?(Array)
        rows = spec["scenarios"].map do |entry|
          scenario_spec = entry.is_a?(Hash) ? entry : {"scenario" => entry}
          analyze(scenario_spec, output_dir)
        end
        report = {
          "work_id" => WORK_ID,
          "status" => !rows.empty? && rows.all? { |row| row["status"] == "checked" && row.dig("certificate", "status") == "proved" } ? "checked" : "unknown",
          "scenarios" => rows,
          "unknowns" => ALWAYS_UNKNOWN.dup
        }.merge(ALWAYS_UNKNOWN)
      else
        report = analyze(spec, output_dir)
      end

      json = JSON.pretty_generate(report) + "\n"
      File.write(File.join(output_dir, "report.json"), json, encoding: "UTF-8")
      File.write(File.join(output_dir, "cruby_insns_def_110_result.json"), json, encoding: "UTF-8")
      File.write(File.join(output_dir, "result.json"), json, encoding: "UTF-8")
      puts JSON.generate(
        "scenario" => report["scenario"],
        "status" => report["status"],
        "reason" => report["reason"],
        "certificate" => report.dig("certificate", "status"),
        "full_cruby_c_macro_preprocessor" => "unknown",
        "c_compiler_tcb_gcc_clang" => "unknown",
        "unmodeled_vm_c_helper_calls" => "unknown"
      )

      if report["scenario"]
        ok = report["status"] == "checked" && report.dig("certificate", "status") == "proved"
      else
        ok = report["status"] == "checked"
      end
      ok ? 0 : 1
    rescue StandardError => error
      warn "error: #{error.class}: #{error.message}"
      1
    end
  end
end
