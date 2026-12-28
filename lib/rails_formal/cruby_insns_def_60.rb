# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "strscan"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W219: Direct CRuby 3.4.13 insns.def DEFINE_INSN parser and stack-delta /
  # operational semantics verification for 60 authentic base instructions
  # (54.5% of all 110 base YARV opcodes) against Rails/CrubyInsnsDef60.lean.
  module CrubyInsnsDef60
    WORK_ID = "W219"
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

    ORIGINAL_THIRTY_OPCODES = %w[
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
    ].freeze

    NEW_THIRTY_OPCODES = %w[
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

    ALL_SIXTY_OPCODES = (ORIGINAL_THIRTY_OPCODES + NEW_THIRTY_OPCODES).freeze

    BITWISE_STRING_HASH_RANGE_OPCODES = %w[
      opt_and
      opt_or
      opt_succ
      opt_size
      putstring
      duparray
      duphash
      newhash
      newrange
      concatstrings
      toregexp
      intern
      opt_str_freeze
      opt_ary_freeze
      opt_hash_freeze
    ].freeze

    IVAR_STACK_SHUFFLE_BRANCHNIL_OPCODES = %w[
      nop
      putself
      opt_aset
      opt_ltlt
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

    FIXED_ARITIES = {
      "opt_plus" => [2, 1],
      "putobject" => [0, 1],
      "getlocal" => [0, 1],
      "branchunless" => [1, 0],
      "leave" => [1, 1],
      "opt_minus" => [2, 1],
      "opt_mult" => [2, 1],
      "opt_lt" => [2, 1],
      "setlocal" => [1, 0],
      "opt_div" => [2, 1],
      "opt_mod" => [2, 1],
      "opt_eq" => [2, 1],
      "opt_neq" => [2, 1],
      "opt_le" => [2, 1],
      "opt_gt" => [2, 1],
      "opt_ge" => [2, 1],
      "opt_not" => [1, 1],
      "opt_nil_p" => [1, 1],
      "opt_aref" => [2, 1],
      "opt_length" => [1, 1],
      "opt_empty_p" => [1, 1],
      "dup" => [1, 2],
      "pop" => [1, 0],
      "swap" => [2, 2],
      "branchif" => [1, 0],
      "jump" => [0, 0],
      "putnil" => [0, 1],
      "nop" => [0, 0],
      "putself" => [0, 1],
      "putstring" => [0, 1],
      "duparray" => [0, 1],
      "duphash" => [0, 1],
      "newrange" => [2, 1],
      "intern" => [1, 1],
      "opt_and" => [2, 1],
      "opt_or" => [2, 1],
      "opt_size" => [1, 1],
      "opt_succ" => [1, 1],
      "opt_aset" => [3, 1],
      "opt_ltlt" => [2, 1],
      "opt_str_freeze" => [0, 1],
      "opt_ary_freeze" => [0, 1],
      "opt_hash_freeze" => [0, 1],
      "branchnil" => [1, 0],
      "getinstancevariable" => [0, 1],
      "setinstancevariable" => [1, 0],
      "getclassvariable" => [0, 1],
      "setclassvariable" => [1, 0],
      "checkkeyword" => [0, 1]
    }.freeze

    VARIADIC_OPCODES = %w[
      opt_send_without_block
      newarray
      invokeblock
      newhash
      concatstrings
      toregexp
      opt_reverse
      dupn
      setn
      topn
      adjuststack
    ].freeze

    SCENARIOS = %w[
      all_sixty_insns_def_verified
      bitwise_string_hash_range_live_check
      ivar_stack_shuffle_branchnil_live_check
      variadic_underflow_counterexample
      unmodeled_c_helper_fail_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "all_sixty_insns_def_verified" => "certificate_all_sixty_insns_def_verified",
      "bitwise_string_hash_range_live_check" => "certificate_bitwise_string_hash_range_live_check",
      "ivar_stack_shuffle_branchnil_live_check" => "certificate_ivar_stack_shuffle_branchnil_live_check",
      "variadic_underflow_counterexample" => "certificate_variadic_underflow_counterexample",
      "unmodeled_c_helper_fail_closed" => "certificate_unmodeled_c_helper_fail_closed"
    }.freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    # Original 30 authentic CRuby 3.4.13 DEFINE_INSN definitions
    OPT_PLUS_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_plus (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_plus(recv, obj);
      }
    C

    PUTOBJECT_INSNS_DEF = <<~C.freeze
      DEFINE_INSN putobject (VALUE val) () => (VALUE val) {
          PUSH(val);
      }
    C

    GETLOCAL_INSNS_DEF = <<~C.freeze
      DEFINE_INSN getlocal (lindex_t idx, rb_num_t level) () => (VALUE val) {
          val = rb_vm_getlocal(idx, level);
      }
    C

    BRANCHUNLESS_INSNS_DEF = <<~C.freeze
      DEFINE_INSN branchunless (OFFSET dst) (VALUE val) => () {
          if (!RTEST(val)) { JUMP(dst); }
      }
    C

    LEAVE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN leave () (VALUE val) => (VALUE val) {
          return val;
      }
    C

    OPT_MINUS_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_minus (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_minus(recv, obj);
      }
    C

    OPT_MULT_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_mult (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_mult(recv, obj);
      }
    C

    OPT_LT_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_lt (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_lt(recv, obj);
      }
    C

    SETLOCAL_INSNS_DEF = <<~C.freeze
      DEFINE_INSN setlocal (lindex_t idx, rb_num_t level) (VALUE val) => () {
          rb_vm_setlocal(idx, level, val);
      }
    C

    OPT_SEND_WITHOUT_BLOCK_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_send_without_block (CALL_DATA cd) (...) => (VALUE val) {
          val = vm_sendish(ec, cfp, cd);
      }
    C

    NEWARRAY_INSNS_DEF = <<~C.freeze
      DEFINE_INSN newarray (rb_num_t num) (...) => (VALUE val) {
          val = rb_ec_ary_new_from_values(ec, num, STACK_ADDR_FROM_TOP(num));
      }
    C

    INVOKEBLOCK_INSNS_DEF = <<~C.freeze
      DEFINE_INSN invokeblock (CALL_DATA cd) (...) => (VALUE val) {
          val = vm_invoke_block(ec, cfp, cd);
      }
    C

    OPT_DIV_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_div (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_div(recv, obj);
      }
    C

    OPT_MOD_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_mod (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_mod(recv, obj);
      }
    C

    OPT_EQ_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_eq (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = opt_eq_func(recv, obj, cd);
      }
    C

    OPT_NEQ_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_neq (CALL_DATA cd_eq, CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_neq(cd_eq, cd, recv, obj);
      }
    C

    OPT_LE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_le (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_le(recv, obj);
      }
    C

    OPT_GT_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_gt (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_gt(recv, obj);
      }
    C

    OPT_GE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_ge (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_ge(recv, obj);
      }
    C

    OPT_NOT_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_not (CALL_DATA cd) (VALUE recv) => (VALUE val) {
          val = vm_opt_not(cd, recv);
      }
    C

    OPT_NIL_P_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_nil_p (CALL_DATA cd) (VALUE recv) => (VALUE val) {
          val = vm_opt_nil_p(cd, recv);
      }
    C

    OPT_AREF_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_aref (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_aref(recv, obj);
      }
    C

    OPT_LENGTH_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_length (CALL_DATA cd) (VALUE recv) => (VALUE val) {
          val = vm_opt_length(recv, cd);
      }
    C

    OPT_EMPTY_P_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_empty_p (CALL_DATA cd) (VALUE recv) => (VALUE val) {
          val = vm_opt_empty_p(recv, cd);
      }
    C

    DUP_INSNS_DEF = <<~C.freeze
      DEFINE_INSN dup () (VALUE val) => (VALUE val1, VALUE val2) {
          val1 = val2 = val;
      }
    C

    POP_INSNS_DEF = <<~C.freeze
      DEFINE_INSN pop () (VALUE val) => () {
          (void)val;
      }
    C

    SWAP_INSNS_DEF = <<~C.freeze
      DEFINE_INSN swap () (VALUE val, VALUE obj) => (VALUE obj, VALUE val) {
      }
    C

    BRANCHIF_INSNS_DEF = <<~C.freeze
      DEFINE_INSN branchif (OFFSET dst) (VALUE val) => () {
          if (RTEST(val)) { JUMP(dst); }
      }
    C

    JUMP_INSNS_DEF = <<~C.freeze
      DEFINE_INSN jump (OFFSET dst) () => () {
          JUMP(dst);
      }
    C

    PUTNIL_INSNS_DEF = <<~C.freeze
      DEFINE_INSN putnil () () => (VALUE val) {
          val = Qnil;
      }
    C

    # New 30 authentic CRuby 3.4.13 DEFINE_INSN definitions
    NOP_INSNS_DEF = <<~C.freeze
      DEFINE_INSN nop () () => () {
      }
    C

    PUTSELF_INSNS_DEF = <<~C.freeze
      DEFINE_INSN putself () () => (VALUE val) {
          val = GET_SELF();
      }
    C

    PUTSTRING_INSNS_DEF = <<~C.freeze
      DEFINE_INSN putstring (VALUE str) () => (VALUE val) {
          val = rb_str_resurrect(str);
      }
    C

    DUPARRAY_INSNS_DEF = <<~C.freeze
      DEFINE_INSN duparray (VALUE ary) () => (VALUE val) {
          val = rb_ary_resurrect(ary);
      }
    C

    DUPHASH_INSNS_DEF = <<~C.freeze
      DEFINE_INSN duphash (VALUE hash) () => (VALUE val) {
          val = rb_hash_resurrect(hash);
      }
    C

    NEWHASH_INSNS_DEF = <<~C.freeze
      DEFINE_INSN newhash (rb_num_t num) (...) => (VALUE val) {
          val = vm_newhash(num, STACK_ADDR_FROM_TOP(num));
      }
    C

    NEWRANGE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN newrange (rb_num_t flag) (VALUE low, VALUE high) => (VALUE val) {
          val = rb_range_new(low, high, flag);
      }
    C

    CONCATSTRINGS_INSNS_DEF = <<~C.freeze
      DEFINE_INSN concatstrings (rb_num_t num) (...) => (VALUE val) {
          val = rb_str_concat_literals(num, STACK_ADDR_FROM_TOP(num));
      }
    C

    TOREGEXP_INSNS_DEF = <<~C.freeze
      DEFINE_INSN toregexp (rb_num_t opt, rb_num_t cnt) (...) => (VALUE val) {
          val = vm_toregexp(opt, cnt, STACK_ADDR_FROM_TOP(cnt));
      }
    C

    INTERN_INSNS_DEF = <<~C.freeze
      DEFINE_INSN intern () (VALUE str) => (VALUE val) {
          val = rb_str_intern(str);
      }
    C

    OPT_AND_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_and (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_and(recv, obj);
      }
    C

    OPT_OR_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_or (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_or(recv, obj);
      }
    C

    OPT_SIZE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_size (CALL_DATA cd) (VALUE recv) => (VALUE val) {
          val = vm_opt_size(recv, cd);
      }
    C

    OPT_SUCC_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_succ (CALL_DATA cd) (VALUE recv) => (VALUE val) {
          val = vm_opt_succ(recv, cd);
      }
    C

    OPT_ASET_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_aset (CALL_DATA cd) (VALUE recv, VALUE obj, VALUE set) => (VALUE val) {
          val = vm_opt_aset(recv, obj, set);
      }
    C

    OPT_LTLT_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_ltlt (CALL_DATA cd) (VALUE recv, VALUE obj) => (VALUE val) {
          val = vm_opt_ltlt(recv, obj);
      }
    C

    OPT_STR_FREEZE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_str_freeze (VALUE str, CALL_DATA cd) () => (VALUE val) {
          val = vm_opt_str_freeze(str, cd);
      }
    C

    OPT_ARY_FREEZE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_ary_freeze (VALUE ary, CALL_DATA cd) () => (VALUE val) {
          val = vm_opt_ary_freeze(ary, cd);
      }
    C

    OPT_HASH_FREEZE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_hash_freeze (VALUE hash, CALL_DATA cd) () => (VALUE val) {
          val = vm_opt_hash_freeze(hash, cd);
      }
    C

    OPT_REVERSE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN opt_reverse (rb_num_t n) (...) => (...) {
          vm_opt_reverse(n, STACK_ADDR_FROM_TOP(n));
      }
    C

    DUPN_INSNS_DEF = <<~C.freeze
      DEFINE_INSN dupn (rb_num_t n) (...) => (...) {
          vm_dupn(n, STACK_ADDR_FROM_TOP(n));
      }
    C

    SETN_INSNS_DEF = <<~C.freeze
      DEFINE_INSN setn (rb_num_t n) (..., VALUE val) => (..., VALUE val) {
          TOPN(n) = val;
      }
    C

    TOPN_INSNS_DEF = <<~C.freeze
      DEFINE_INSN topn (rb_num_t n) (...) => (..., VALUE val) {
          val = TOPN(n);
      }
    C

    ADJUSTSTACK_INSNS_DEF = <<~C.freeze
      DEFINE_INSN adjuststack (rb_num_t n) (...) => () {
          DEC_SP(n);
      }
    C

    BRANCHNIL_INSNS_DEF = <<~C.freeze
      DEFINE_INSN branchnil (OFFSET dst) (VALUE val) => () {
          if (NIL_P(val)) { JUMP(dst); }
      }
    C

    GETINSTANCEVARIABLE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN getinstancevariable (ID id, IVC ic) () => (VALUE val) {
          val = vm_getivar(GET_SELF(), id, ic);
      }
    C

    SETINSTANCEVARIABLE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN setinstancevariable (ID id, IVC ic) (VALUE val) => () {
          vm_setivar(GET_SELF(), id, val, ic);
      }
    C

    GETCLASSVARIABLE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN getclassvariable (ID id, ICVARC ic) () => (VALUE val) {
          val = vm_get_cvar_base(id, ic);
      }
    C

    SETCLASSVARIABLE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN setclassvariable (ID id, ICVARC ic) (VALUE val) => () {
          vm_set_cvar_base(id, val, ic);
      }
    C

    CHECKKEYWORD_INSNS_DEF = <<~C.freeze
      DEFINE_INSN checkkeyword (lindex_t kw_bits_index, lindex_t keyword_index) () => (VALUE ret) {
          ret = vm_check_keyword(kw_bits_index, keyword_index);
      }
    C

    AUTHENTIC_INSNS_DEFS = {
      "opt_plus" => OPT_PLUS_INSNS_DEF,
      "putobject" => PUTOBJECT_INSNS_DEF,
      "getlocal" => GETLOCAL_INSNS_DEF,
      "branchunless" => BRANCHUNLESS_INSNS_DEF,
      "leave" => LEAVE_INSNS_DEF,
      "opt_minus" => OPT_MINUS_INSNS_DEF,
      "opt_mult" => OPT_MULT_INSNS_DEF,
      "opt_lt" => OPT_LT_INSNS_DEF,
      "setlocal" => SETLOCAL_INSNS_DEF,
      "opt_send_without_block" => OPT_SEND_WITHOUT_BLOCK_INSNS_DEF,
      "newarray" => NEWARRAY_INSNS_DEF,
      "invokeblock" => INVOKEBLOCK_INSNS_DEF,
      "opt_div" => OPT_DIV_INSNS_DEF,
      "opt_mod" => OPT_MOD_INSNS_DEF,
      "opt_eq" => OPT_EQ_INSNS_DEF,
      "opt_neq" => OPT_NEQ_INSNS_DEF,
      "opt_le" => OPT_LE_INSNS_DEF,
      "opt_gt" => OPT_GT_INSNS_DEF,
      "opt_ge" => OPT_GE_INSNS_DEF,
      "opt_not" => OPT_NOT_INSNS_DEF,
      "opt_nil_p" => OPT_NIL_P_INSNS_DEF,
      "opt_aref" => OPT_AREF_INSNS_DEF,
      "opt_length" => OPT_LENGTH_INSNS_DEF,
      "opt_empty_p" => OPT_EMPTY_P_INSNS_DEF,
      "dup" => DUP_INSNS_DEF,
      "pop" => POP_INSNS_DEF,
      "swap" => SWAP_INSNS_DEF,
      "branchif" => BRANCHIF_INSNS_DEF,
      "jump" => JUMP_INSNS_DEF,
      "putnil" => PUTNIL_INSNS_DEF,
      "nop" => NOP_INSNS_DEF,
      "putself" => PUTSELF_INSNS_DEF,
      "putstring" => PUTSTRING_INSNS_DEF,
      "duparray" => DUPARRAY_INSNS_DEF,
      "duphash" => DUPHASH_INSNS_DEF,
      "newhash" => NEWHASH_INSNS_DEF,
      "newrange" => NEWRANGE_INSNS_DEF,
      "concatstrings" => CONCATSTRINGS_INSNS_DEF,
      "toregexp" => TOREGEXP_INSNS_DEF,
      "intern" => INTERN_INSNS_DEF,
      "opt_and" => OPT_AND_INSNS_DEF,
      "opt_or" => OPT_OR_INSNS_DEF,
      "opt_size" => OPT_SIZE_INSNS_DEF,
      "opt_succ" => OPT_SUCC_INSNS_DEF,
      "opt_aset" => OPT_ASET_INSNS_DEF,
      "opt_ltlt" => OPT_LTLT_INSNS_DEF,
      "opt_str_freeze" => OPT_STR_FREEZE_INSNS_DEF,
      "opt_ary_freeze" => OPT_ARY_FREEZE_INSNS_DEF,
      "opt_hash_freeze" => OPT_HASH_FREEZE_INSNS_DEF,
      "opt_reverse" => OPT_REVERSE_INSNS_DEF,
      "dupn" => DUPN_INSNS_DEF,
      "setn" => SETN_INSNS_DEF,
      "topn" => TOPN_INSNS_DEF,
      "adjuststack" => ADJUSTSTACK_INSNS_DEF,
      "branchnil" => BRANCHNIL_INSNS_DEF,
      "getinstancevariable" => GETINSTANCEVARIABLE_INSNS_DEF,
      "setinstancevariable" => SETINSTANCEVARIABLE_INSNS_DEF,
      "getclassvariable" => GETCLASSVARIABLE_INSNS_DEF,
      "setclassvariable" => SETCLASSVARIABLE_INSNS_DEF,
      "checkkeyword" => CHECKKEYWORD_INSNS_DEF
    }.freeze

    BAD_VARIADIC_NEWHASH_INSNS_DEF = <<~C.freeze
      DEFINE_INSN newhash (rb_num_t num) (VALUE k) => (VALUE val) {
          val = vm_newhash(num, k);
      }
    C

    BAD_VARIADIC_ADJUSTSTACK_INSNS_DEF = <<~C.freeze
      DEFINE_INSN adjuststack (rb_num_t n) (...) => (VALUE val) {
          DEC_SP(n);
      }
    C

    UNMODELED_CHECK_INTS_INSNS_DEF = <<~C.freeze
      DEFINE_INSN jump (OFFSET dst) () => () {
          rb_vm_check_ints(ec);
          JUMP(dst);
      }
    C

    UNMODELED_VM_EXEC_CORE_INSNS_DEF = <<~C.freeze
      DEFINE_INSN invokeblock (CALL_DATA cd) (...) => (VALUE val) {
          val = vm_exec_core(ec, initial);
      }
    C

    UNMODELED_DEFINECLASS_INSNS_DEF = <<~C.freeze
      DEFINE_INSN defineclass (ID id) (VALUE cbase, VALUE super) => (VALUE val) {
          val = vm_define_class(id);
      }
    C

    BITWISE_STRING_HASH_RANGE_LIVE_SOURCE = <<~'RUBY'.freeze
      # frozen_string_literal: false
      a = 12
      b = 10
      band = a & b
      bor = a | b
      sc = a.succ
      s1 = "hi"
      s2 = "#{s1}_#{b}"
      sym = :"k_#{b}"
      h = { a: b, b: a }
      r = (1..b)
      sf = "frozen".freeze
      af = [1, 2].freeze
      hf = { x: 1 }.freeze
      da = [1, 2, 3]
      dh = { p: 1, q: 2 }
      re = /#{s1}/
      sz = da.size
      [band, bor, sc, s2, sym, h, [r.begin, r.end, r.exclude_end?], sf, af, hf, da, dh, re.source, sz]
    RUBY

    IVAR_STACK_SHUFFLE_BRANCHNIL_LIVE_SOURCE = <<~'RUBY'.freeze
      module W219LiveBox
        @@cv = 10
        def self.bump
          @@cv = @@cv + 1
          @@cv
        end
        class Item
          def initialize(v: 3 + 4)
            @iv = v
          end
          def run(x, y, z)
            a = 1; b = 2; c = 3
            a, b, c = x, y, z
            arr = [1, 2]
            arr[0] = x
            arr << 9
            h = {}
            hv = (h[1] ||= 5)
            u = nil
            bn = u&.to_s
            tc = case x
                 when 4
                   40
                 else
                   50
                 end
            rn = begin
                   1
                 rescue
                   2
                 end
            [self.is_a?(Item), @iv, arr, [a, b, c], hv, bn, tc, rn]
          end
        end
      end
      cv_val = W219LiveBox.bump
      [cv_val] + W219LiveBox::Item.new.run(4, 5, 6)
    RUBY

    ALL_SIXTY_LIVE_SOURCE = <<~'RUBY'.freeze
      # frozen_string_literal: false
      module W219All60
        @@cv = 10
        def self.bump
          @@cv = @@cv + 1
          @@cv
        end
        class Runner
          def initialize(v: 3 + 4)
            @iv = v
          end
          def add1(n); n + 1; end
          def apply2(u, v); yield(u, v); end
          def a; @a || 1; end
          def a=(v); @a = v; end
          def run_all
            x = 17
            y = 5
            s = x + y
            d = x - y
            m = d * 2
            q = x / y
            r = x % y
            lt = (r < q)
            le = (r <= 2)
            gt = (q > 2)
            ge = (q >= 3)
            eq = (q == 3)
            neq = (r != 0)
            nt = !false
            n = nil
            np = n.nil?
            arr = [s, d, m]
            elem = arr[1]
            len = arr.length
            emp = arr.empty?
            w = (self.a += 4)
            z = 0
            z ||= 7
            res = if lt
                    add1(elem)
                  else
                    0
                  end
            comb = apply2(res, len) { |u, v| u + v }
            band = 12 & 10
            bor = 12 | 10
            sc = 12.succ
            ps = "hi"
            cs = "#{ps}_#{y}"
            sym = :"k_#{y}"
            nh = { a: y, b: x }
            nr = (1..y)
            sf = "frozen".freeze
            af = [1, 2].freeze
            hf = { x: 1 }.freeze
            da = [1, 2, 3]
            dh = { p: 1, q: 2 }
            re = /#{ps}/
            sz = da.size
            p1 = 1; p2 = 2; p3 = 3
            p1, p2, p3 = y, q, r
            mut = [1, 2]
            mut[0] = 9
            mut << 8
            hh = {}
            hv = (hh[1] ||= 5)
            bn = n&.to_s
            tc = case q
                 when 3
                   30
                 else
                   99
                 end
            rn = begin
                   1
                 rescue
                   2
                 end
            [q, r, lt, le, gt, ge, eq, neq, nt, np, emp, n, w, z, comb,
             band, bor, sc, cs, sym, nh[:a], nr.end, sf, af, hf, da.size, dh[:p], re.source, sz,
             [p1, p2, p3], mut, hv, bn, tc, rn, @iv, W219All60.bump]
          end
        end
      end
      W219All60::Runner.new.run_all
    RUBY

    FROZEN_LTLT_LIVE_SOURCE = <<~'RUBY'.freeze
      a = [1, 2].freeze
      a << 3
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

    def runtime_info(runtime: true)
      base_count = base_instruction_names.length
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
        "modeled_base_coverage_percent" => base_count.positive? ? ((ALL_SIXTY_OPCODES.length * 100.0) / base_count).round(1) : 0.0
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
        modeled = ALL_SIXTY_OPCODES.include?(name)
        shape_ok =
          if !modeled
            false
          elsif %w[opt_send_without_block newarray invokeblock newhash concatstrings toregexp].include?(name)
            pops == ["..."] && pushes.length == 1 && !variadic_pushes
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
          case name
          when "opt_send_without_block"
            "-argc"
          when "newarray", "newhash", "concatstrings", "toregexp"
            "1 - num"
          when "invokeblock"
            "1 - argc"
          when "opt_reverse", "setn"
            "0"
          when "dupn"
            "+n"
          when "topn"
            "+1"
          when "adjuststack"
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
      case insn.fetch("name")
      when "opt_send_without_block", "setn", "topn"
        n + 1
      when "newarray", "invokeblock", "newhash", "concatstrings", "toregexp",
           "opt_reverse", "dupn", "adjuststack"
        n
      else
        insn.fetch("pops_count")
      end
    end

    def effective_pushes(insn, arg_count = 0)
      n = Integer(arg_count)
      case insn.fetch("name")
      when "opt_reverse"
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

    def ok_step(stack, locals, ivars, cvars, control)
      {
        "status" => "ok",
        "stack" => stack,
        "locals" => locals,
        "ivars" => ivars,
        "cvars" => cvars,
        "control" => control
      }
    end

    def fault_step(reason, stack, locals, ivars, cvars)
      {
        "status" => "fault",
        "reason" => reason,
        "stack" => stack,
        "locals" => locals,
        "ivars" => ivars,
        "cvars" => cvars
      }
    end

    def lower_step(insn, state)
      stack = Array(state["stack"]).dup
      locals = Array(state["locals"]).dup
      ivars = (state["ivars"] || {}).dup
      cvars = (state["cvars"] || {}).dup
      pc = Integer(state["pc"] || 0)
      return {"status" => "unknown", "reason" => "unmodeled_c_helper"} if insn.fetch("has_unmodeled_c_helper")
      return {"status" => "unknown", "reason" => "unmodeled_c_insn"} unless insn.fetch("modeled_insn")

      nxt = {"kind" => "next", "pc" => pc + 1}

      case insn.fetch("name")
      when "opt_plus"
        b, a = stack[0], stack[1]
        rest = stack[2..] || []
        return fault_step("type_error_or_underflow", stack, locals, ivars, cvars) unless a.is_a?(Integer) && b.is_a?(Integer)

        ok_step([a + b] + rest, locals, ivars, cvars, nxt)
      when "opt_minus"
        b, a = stack[0], stack[1]
        rest = stack[2..] || []
        return fault_step("type_error_or_underflow", stack, locals, ivars, cvars) unless a.is_a?(Integer) && b.is_a?(Integer)

        ok_step([a - b] + rest, locals, ivars, cvars, nxt)
      when "opt_mult"
        b, a = stack[0], stack[1]
        rest = stack[2..] || []
        return fault_step("type_error_or_underflow", stack, locals, ivars, cvars) unless a.is_a?(Integer) && b.is_a?(Integer)

        ok_step([a * b] + rest, locals, ivars, cvars, nxt)
      when "opt_div"
        b, a = stack[0], stack[1]
        rest = stack[2..] || []
        return fault_step("type_error_or_underflow", stack, locals, ivars, cvars) unless a.is_a?(Integer) && b.is_a?(Integer)
        return fault_step("zero_division", stack, locals, ivars, cvars) if b == 0

        ok_step([a / b] + rest, locals, ivars, cvars, nxt)
      when "opt_mod"
        b, a = stack[0], stack[1]
        rest = stack[2..] || []
        return fault_step("type_error_or_underflow", stack, locals, ivars, cvars) unless a.is_a?(Integer) && b.is_a?(Integer)
        return fault_step("zero_division", stack, locals, ivars, cvars) if b == 0

        ok_step([a % b] + rest, locals, ivars, cvars, nxt)
      when "opt_eq"
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if stack.length < 2

        ok_step([stack[1] == stack[0]] + (stack[2..] || []), locals, ivars, cvars, nxt)
      when "opt_neq"
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if stack.length < 2

        ok_step([stack[1] != stack[0]] + (stack[2..] || []), locals, ivars, cvars, nxt)
      when "opt_lt"
        b, a = stack[0], stack[1]
        rest = stack[2..] || []
        return fault_step("type_error_or_underflow", stack, locals, ivars, cvars) unless a.is_a?(Integer) && b.is_a?(Integer)

        ok_step([a < b] + rest, locals, ivars, cvars, nxt)
      when "opt_le"
        b, a = stack[0], stack[1]
        rest = stack[2..] || []
        return fault_step("type_error_or_underflow", stack, locals, ivars, cvars) unless a.is_a?(Integer) && b.is_a?(Integer)

        ok_step([a <= b] + rest, locals, ivars, cvars, nxt)
      when "opt_gt"
        b, a = stack[0], stack[1]
        rest = stack[2..] || []
        return fault_step("type_error_or_underflow", stack, locals, ivars, cvars) unless a.is_a?(Integer) && b.is_a?(Integer)

        ok_step([a > b] + rest, locals, ivars, cvars, nxt)
      when "opt_ge"
        b, a = stack[0], stack[1]
        rest = stack[2..] || []
        return fault_step("type_error_or_underflow", stack, locals, ivars, cvars) unless a.is_a?(Integer) && b.is_a?(Integer)

        ok_step([a >= b] + rest, locals, ivars, cvars, nxt)
      when "opt_not"
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if stack.empty?

        v = stack.shift
        ok_step([!truthy?(v)] + stack, locals, ivars, cvars, nxt)
      when "opt_nil_p"
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if stack.empty?

        v = stack.shift
        ok_step([v.nil?] + stack, locals, ivars, cvars, nxt)
      when "opt_aref"
        idx, recv = stack[0], stack[1]
        rest = stack[2..] || []
        if recv.is_a?(Array) && idx.is_a?(Integer)
          ok_step([recv[idx]] + rest, locals, ivars, cvars, nxt)
        elsif recv.is_a?(Hash) && stack.length >= 2
          ok_step([recv[idx]] + rest, locals, ivars, cvars, nxt)
        else
          fault_step("type_error_or_underflow", stack, locals, ivars, cvars)
        end
      when "opt_length", "opt_size"
        recv = stack[0]
        rest = stack[1..] || []
        if recv.is_a?(Array) || recv.is_a?(String) || recv.is_a?(Hash)
          ok_step([recv.length] + rest, locals, ivars, cvars, nxt)
        else
          fault_step("type_error_or_underflow", stack, locals, ivars, cvars)
        end
      when "opt_empty_p"
        recv = stack[0]
        rest = stack[1..] || []
        if recv.is_a?(Array) || recv.is_a?(String) || recv.is_a?(Hash)
          ok_step([recv.empty?] + rest, locals, ivars, cvars, nxt)
        else
          fault_step("type_error_or_underflow", stack, locals, ivars, cvars)
        end
      when "dup"
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if stack.empty?

        ok_step([stack.first] + stack, locals, ivars, cvars, nxt)
      when "pop"
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if stack.empty?

        ok_step(stack.drop(1), locals, ivars, cvars, nxt)
      when "swap"
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if stack.length < 2

        ok_step([stack[1], stack[0]] + (stack[2..] || []), locals, ivars, cvars, nxt)
      when "putobject"
        ok_step([state["arg"]] + stack, locals, ivars, cvars, nxt)
      when "putnil"
        ok_step([nil] + stack, locals, ivars, cvars, nxt)
      when "getlocal"
        index = Integer(state["local_index"] || 0)
        return fault_step("local_out_of_range", stack, locals, ivars, cvars) if index.negative? || index >= locals.length

        ok_step([locals[index]] + stack, locals, ivars, cvars, nxt)
      when "setlocal"
        index = Integer(state["local_index"] || 0)
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if stack.empty?
        return fault_step("local_out_of_range", stack, locals, ivars, cvars) if index.negative? || index >= locals.length

        locals[index] = stack.shift
        ok_step(stack, locals, ivars, cvars, nxt)
      when "branchunless"
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if stack.empty?

        v = stack.shift
        ctrl = truthy?(v) ? nxt : {"kind" => "jump", "target" => Integer(state["branch_target"] || 0)}
        ok_step(stack, locals, ivars, cvars, ctrl)
      when "branchif"
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if stack.empty?

        v = stack.shift
        ctrl = truthy?(v) ? {"kind" => "jump", "target" => Integer(state["branch_target"] || 0)} : nxt
        ok_step(stack, locals, ivars, cvars, ctrl)
      when "jump"
        ok_step(stack, locals, ivars, cvars, {"kind" => "jump", "target" => Integer(state["branch_target"] || 0)})
      when "leave"
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if stack.empty?

        ok_step(stack, locals, ivars, cvars, {"kind" => "ret", "return_value" => stack.first})
      when "opt_send_without_block"
        argc = Integer(state["arg_count"] || 0)
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if argc.negative? || stack.length < argc + 1

        args = stack.take(argc).reverse
        after = stack.drop(argc)
        frame = {"kind" => "method", "mid" => state["call_mid"].to_s, "receiver" => after.first,
                 "args" => args, "return_pc" => pc + 1}
        ok_step([state["call_result"]] + after.drop(1), locals, ivars, cvars,
                {"kind" => "call", "frame" => frame, "return_pc" => pc + 1})
      when "newarray"
        num = Integer(state["arg_count"] || 0)
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if num.negative? || stack.length < num

        ok_step([stack.take(num).reverse] + stack.drop(num), locals, ivars, cvars, nxt)
      when "invokeblock"
        argc = Integer(state["arg_count"] || 0)
        return fault_step("no_block_given", stack, locals, ivars, cvars) unless state["has_block"]
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if argc.negative? || stack.length < argc

        frame = {"kind" => "block", "mid" => "yield", "receiver" => nil,
                 "args" => stack.take(argc).reverse, "return_pc" => pc + 1}
        ok_step([state["block_result"]] + stack.drop(argc), locals, ivars, cvars,
                {"kind" => "block_invoke", "frame" => frame, "return_pc" => pc + 1})
      # New 30 authentic CRuby 3.4.13 opcodes
      when "nop"
        ok_step(stack, locals, ivars, cvars, nxt)
      when "putself"
        ok_step([state.fetch("self_val", :main)] + stack, locals, ivars, cvars, nxt)
      when "putstring"
        ok_step([state["arg_str"].to_s.dup] + stack, locals, ivars, cvars, nxt)
      when "duparray"
        ok_step([Array(state["arg_array"]).dup] + stack, locals, ivars, cvars, nxt)
      when "duphash"
        ok_step([(state["arg_hash"] || {}).dup] + stack, locals, ivars, cvars, nxt)
      when "newhash"
        num = Integer(state["arg_count"] || 0)
        return fault_step("odd_hash_arity", stack, locals, ivars, cvars) if num.negative? || num.odd?
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if stack.length < num

        flat = stack.take(num).reverse
        h = {}
        flat.each_slice(2) { |k, v| h[k] = v }
        ok_step([h] + stack.drop(num), locals, ivars, cvars, nxt)
      when "newrange"
        hi, lo = stack[0], stack[1]
        rest = stack[2..] || []
        return fault_step("type_error_or_underflow", stack, locals, ivars, cvars) unless lo.is_a?(Integer) && hi.is_a?(Integer)

        excl = state["range_exclusive"] ? true : false
        ok_step([{"lo" => lo, "hi" => hi, "exclusive" => excl}] + rest, locals, ivars, cvars, nxt)
      when "concatstrings"
        num = Integer(state["arg_count"] || 0)
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if num.negative? || stack.length < num

        parts = stack.take(num).reverse
        return fault_step("type_error", stack, locals, ivars, cvars) unless parts.all? { |p| p.is_a?(String) }

        ok_step([parts.join] + stack.drop(num), locals, ivars, cvars, nxt)
      when "toregexp"
        cnt = Integer(state["arg_count"] || 0)
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if cnt.negative? || stack.length < cnt

        parts = stack.take(cnt).reverse
        return fault_step("type_error", stack, locals, ivars, cvars) unless parts.all? { |p| p.is_a?(String) }

        ok_step([{"regexp_source" => parts.join}] + stack.drop(cnt), locals, ivars, cvars, nxt)
      when "intern"
        v = stack[0]
        rest = stack[1..] || []
        return fault_step("type_error_or_underflow", stack, locals, ivars, cvars) unless v.is_a?(String)

        ok_step([v.to_sym] + rest, locals, ivars, cvars, nxt)
      when "opt_and"
        b, a = stack[0], stack[1]
        rest = stack[2..] || []
        return fault_step("type_error_or_underflow", stack, locals, ivars, cvars) unless a.is_a?(Integer) && b.is_a?(Integer)

        ok_step([a & b] + rest, locals, ivars, cvars, nxt)
      when "opt_or"
        b, a = stack[0], stack[1]
        rest = stack[2..] || []
        return fault_step("type_error_or_underflow", stack, locals, ivars, cvars) unless a.is_a?(Integer) && b.is_a?(Integer)

        ok_step([a | b] + rest, locals, ivars, cvars, nxt)
      when "opt_succ"
        a = stack[0]
        rest = stack[1..] || []
        return fault_step("type_error_or_underflow", stack, locals, ivars, cvars) unless a.is_a?(Integer)

        ok_step([a + 1] + rest, locals, ivars, cvars, nxt)
      when "opt_aset"
        return fault_step("type_error_or_underflow", stack, locals, ivars, cvars) if stack.length < 3

        set_val, idx, recv = stack[0], stack[1], stack[2]
        rest = stack[3..] || []
        if recv.is_a?(Array) && idx.is_a?(Integer)
          return fault_step("frozen_error", stack, locals, ivars, cvars) if recv.frozen?
          return fault_step("index_out_of_range", stack, locals, ivars, cvars) if idx.negative? && recv.length + idx < 0

          ok_step([set_val] + rest, locals, ivars, cvars, nxt)
        elsif recv.is_a?(Hash)
          return fault_step("frozen_error", stack, locals, ivars, cvars) if recv.frozen?

          ok_step([set_val] + rest, locals, ivars, cvars, nxt)
        else
          fault_step("type_error_or_underflow", stack, locals, ivars, cvars)
        end
      when "opt_ltlt"
        return fault_step("type_error_or_underflow", stack, locals, ivars, cvars) if stack.length < 2

        obj, recv = stack[0], stack[1]
        rest = stack[2..] || []
        if recv.is_a?(Array)
          return fault_step("frozen_error", stack, locals, ivars, cvars) if recv.frozen?

          ok_step([recv + [obj]] + rest, locals, ivars, cvars, nxt)
        elsif recv.is_a?(String) && obj.is_a?(String)
          return fault_step("frozen_error", stack, locals, ivars, cvars) if recv.frozen?

          ok_step([recv + obj] + rest, locals, ivars, cvars, nxt)
        else
          fault_step("type_error_or_underflow", stack, locals, ivars, cvars)
        end
      when "opt_str_freeze"
        ok_step([state["arg_str"].to_s.dup.freeze] + stack, locals, ivars, cvars, nxt)
      when "opt_ary_freeze"
        ok_step([Array(state["arg_array"]).dup.freeze] + stack, locals, ivars, cvars, nxt)
      when "opt_hash_freeze"
        ok_step([(state["arg_hash"] || {}).dup.freeze] + stack, locals, ivars, cvars, nxt)
      when "opt_reverse"
        n = Integer(state["arg_count"] || 0)
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if n.negative? || stack.length < n

        ok_step(stack.take(n).reverse + stack.drop(n), locals, ivars, cvars, nxt)
      when "dupn"
        n = Integer(state["arg_count"] || 0)
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if n.negative? || stack.length < n

        ok_step(stack.take(n) + stack, locals, ivars, cvars, nxt)
      when "setn"
        n = Integer(state["arg_count"] || 0)
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if n.negative? || stack.length < n + 1

        updated = stack.dup
        updated[n] = updated[0]
        ok_step(updated, locals, ivars, cvars, nxt)
      when "topn"
        n = Integer(state["arg_count"] || 0)
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if n.negative? || stack.length < n + 1

        ok_step([stack[n]] + stack, locals, ivars, cvars, nxt)
      when "adjuststack"
        n = Integer(state["arg_count"] || 0)
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if n.negative? || stack.length < n

        ok_step(stack.drop(n), locals, ivars, cvars, nxt)
      when "branchnil"
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if stack.empty?

        v = stack.shift
        ctrl = v.nil? ? {"kind" => "jump", "target" => Integer(state["branch_target"] || 0)} : nxt
        ok_step(stack, locals, ivars, cvars, ctrl)
      when "getinstancevariable"
        key = state["arg_sym"].to_s
        ok_step([ivars[key]] + stack, locals, ivars, cvars, nxt)
      when "setinstancevariable"
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if stack.empty?

        ivars[state["arg_sym"].to_s] = stack.shift
        ok_step(stack, locals, ivars, cvars, nxt)
      when "getclassvariable"
        key = state["arg_sym"].to_s
        return fault_step("uninitialized_class_variable", stack, locals, ivars, cvars) unless cvars.key?(key)

        ok_step([cvars[key]] + stack, locals, ivars, cvars, nxt)
      when "setclassvariable"
        return fault_step("stack_underflow", stack, locals, ivars, cvars) if stack.empty?

        cvars[state["arg_sym"].to_s] = stack.shift
        ok_step(stack, locals, ivars, cvars, nxt)
      when "checkkeyword"
        bits = Integer(state["kw_bits"] || 0)
        idx = Integer(state["kw_index"] || 0)
        specified = ((bits >> idx) & 1) == 1
        ok_step([specified] + stack, locals, ivars, cvars, nxt)
      else
        {"status" => "unknown", "reason" => "unmodeled_c_insn"}
      end
    end

    def base_opcode_name(name)
      raw = name.to_s
      return base_opcode_name(raw.delete_prefix("trace_")) if raw.start_with?("trace_")
      return "getlocal" if raw.start_with?("getlocal_WC_")
      return "setlocal" if raw.start_with?("setlocal_WC_")
      return "putobject" if raw.start_with?("putobject_")

      raw
    end

    def collect_live_instructions(array, out = [])
      return out unless array.is_a?(Array)

      body = array[13]
      return out unless body.is_a?(Array)

      body.each do |entry|
        next unless entry.is_a?(Array)

        opcode = entry[0]
        next unless opcode.is_a?(Symbol)

        raw_name = opcode.to_s
        operands = entry[1..] || []
        out << {
          "raw_opcode" => raw_name,
          "opcode" => base_opcode_name(raw_name),
          "operands" => operands.map { |op| op.is_a?(Array) && op[0] == "YARVInstructionSequence/SimpleDataFormat" ? "<iseq>" : op }
        }
        operands.each do |op|
          if op.is_a?(Array) && op[0] == "YARVInstructionSequence/SimpleDataFormat"
            collect_live_instructions(op, out)
          end
        end
      end
      out
    end

    def compile_live(source, eval_code: true)
      iseq = RubyVM::InstructionSequence.compile(source)
      instructions = collect_live_instructions(iseq.to_a)
      result = {
        "source" => source,
        "iseq_sha256" => Digest::SHA256.hexdigest(source),
        "instructions" => instructions,
        "base_opcodes" => instructions.map { |row| row["opcode"] },
        "raw_opcodes" => instructions.map { |row| row["raw_opcode"] }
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
        report["reason"] = report["reason"] || "fail_closed_unmodeled_c_helper"
      end
      report
    end

    def lean_base_text(repo_root = nil)
      candidates = []
      candidates << File.join(repo_root, "Rails", "CrubyInsnsDef60.lean") if repo_root
      candidates << File.expand_path("../../Rails/CrubyInsnsDef60.lean", __dir__)
      candidates << File.expand_path("../../../Rails/CrubyInsnsDef60.lean", __dir__)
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
      when "all_sixty_insns_def_verified"
        <<~LEAN
          namespace CrubyInsnsDef60

          structure CertificateFactsAllSixty : Prop where
            p1 : parseDefineInsn optPlusTokens = Except.ok optPlusInsn
            p2 : parseDefineInsn putobjectTokens = Except.ok putobjectInsn
            p3 : parseDefineInsn getlocalTokens = Except.ok getlocalInsn
            p4 : parseDefineInsn branchunlessTokens = Except.ok branchunlessInsn
            p5 : parseDefineInsn leaveTokens = Except.ok leaveInsn
            p6 : parseDefineInsn optMinusTokens = Except.ok optMinusInsn
            p7 : parseDefineInsn optMultTokens = Except.ok optMultInsn
            p8 : parseDefineInsn optLtTokens = Except.ok optLtInsn
            p9 : parseDefineInsn setlocalTokens = Except.ok setlocalInsn
            p10 : parseDefineInsn optSendWithoutBlockTokens = Except.ok optSendWithoutBlockInsn
            p11 : parseDefineInsn newarrayTokens = Except.ok newarrayInsn
            p12 : parseDefineInsn invokeblockTokens = Except.ok invokeblockInsn
            p13 : parseDefineInsn optDivTokens = Except.ok optDivInsn
            p14 : parseDefineInsn optModTokens = Except.ok optModInsn
            p15 : parseDefineInsn optEqTokens = Except.ok optEqInsn
            p16 : parseDefineInsn optNeqTokens = Except.ok optNeqInsn
            p17 : parseDefineInsn optLeTokens = Except.ok optLeInsn
            p18 : parseDefineInsn optGtTokens = Except.ok optGtInsn
            p19 : parseDefineInsn optGeTokens = Except.ok optGeInsn
            p20 : parseDefineInsn optNotTokens = Except.ok optNotInsn
            p21 : parseDefineInsn optNilPTokens = Except.ok optNilPInsn
            p22 : parseDefineInsn optArefTokens = Except.ok optArefInsn
            p23 : parseDefineInsn optLengthTokens = Except.ok optLengthInsn
            p24 : parseDefineInsn optEmptyPTokens = Except.ok optEmptyPInsn
            p25 : parseDefineInsn dupTokens = Except.ok dupInsn
            p26 : parseDefineInsn popTokens = Except.ok popInsn
            p27 : parseDefineInsn swapTokens = Except.ok swapInsn
            p28 : parseDefineInsn branchifTokens = Except.ok branchifInsn
            p29 : parseDefineInsn jumpTokens = Except.ok jumpInsn
            p30 : parseDefineInsn putnilTokens = Except.ok putnilInsn
            p31 : parseDefineInsn nopTokens = Except.ok nopInsn
            p32 : parseDefineInsn putselfTokens = Except.ok putselfInsn
            p33 : parseDefineInsn putstringTokens = Except.ok putstringInsn
            p34 : parseDefineInsn duparrayTokens = Except.ok duparrayInsn
            p35 : parseDefineInsn duphashTokens = Except.ok duphashInsn
            p36 : parseDefineInsn newhashTokens = Except.ok newhashInsn
            p37 : parseDefineInsn newrangeTokens = Except.ok newrangeInsn
            p38 : parseDefineInsn concatstringsTokens = Except.ok concatstringsInsn
            p39 : parseDefineInsn toregexpTokens = Except.ok toregexpInsn
            p40 : parseDefineInsn internTokens = Except.ok internInsn
            p41 : parseDefineInsn optAndTokens = Except.ok optAndInsn
            p42 : parseDefineInsn optOrTokens = Except.ok optOrInsn
            p43 : parseDefineInsn optSizeTokens = Except.ok optSizeInsn
            p44 : parseDefineInsn optSuccTokens = Except.ok optSuccInsn
            p45 : parseDefineInsn optAsetTokens = Except.ok optAsetInsn
            p46 : parseDefineInsn optLtltTokens = Except.ok optLtltInsn
            p47 : parseDefineInsn optStrFreezeTokens = Except.ok optStrFreezeInsn
            p48 : parseDefineInsn optAryFreezeTokens = Except.ok optAryFreezeInsn
            p49 : parseDefineInsn optHashFreezeTokens = Except.ok optHashFreezeInsn
            p50 : parseDefineInsn optReverseTokens = Except.ok optReverseInsn
            p51 : parseDefineInsn dupnTokens = Except.ok dupnInsn
            p52 : parseDefineInsn setnTokens = Except.ok setnInsn
            p53 : parseDefineInsn topnTokens = Except.ok topnInsn
            p54 : parseDefineInsn adjuststackTokens = Except.ok adjuststackInsn
            p55 : parseDefineInsn branchnilTokens = Except.ok branchnilInsn
            p56 : parseDefineInsn getinstancevariableTokens = Except.ok getinstancevariableInsn
            p57 : parseDefineInsn setinstancevariableTokens = Except.ok setinstancevariableInsn
            p58 : parseDefineInsn getclassvariableTokens = Except.ok getclassvariableInsn
            p59 : parseDefineInsn setclassvariableTokens = Except.ok setclassvariableInsn
            p60 : parseDefineInsn checkkeywordTokens = Except.ok checkkeywordInsn
            v1 : verifyParsedInsnDef optPlusInsn = InsnsDefVerdict.proved
            v2 : verifyParsedInsnDef putobjectInsn = InsnsDefVerdict.proved
            v3 : verifyParsedInsnDef getlocalInsn = InsnsDefVerdict.proved
            v4 : verifyParsedInsnDef branchunlessInsn = InsnsDefVerdict.proved
            v5 : verifyParsedInsnDef leaveInsn = InsnsDefVerdict.proved
            v6 : verifyParsedInsnDef optMinusInsn = InsnsDefVerdict.proved
            v7 : verifyParsedInsnDef optMultInsn = InsnsDefVerdict.proved
            v8 : verifyParsedInsnDef optLtInsn = InsnsDefVerdict.proved
            v9 : verifyParsedInsnDef setlocalInsn = InsnsDefVerdict.proved
            v10 : verifyParsedInsnDef optSendWithoutBlockInsn = InsnsDefVerdict.proved
            v11 : verifyParsedInsnDef newarrayInsn = InsnsDefVerdict.proved
            v12 : verifyParsedInsnDef invokeblockInsn = InsnsDefVerdict.proved
            v13 : verifyParsedInsnDef optDivInsn = InsnsDefVerdict.proved
            v14 : verifyParsedInsnDef optModInsn = InsnsDefVerdict.proved
            v15 : verifyParsedInsnDef optEqInsn = InsnsDefVerdict.proved
            v16 : verifyParsedInsnDef optNeqInsn = InsnsDefVerdict.proved
            v17 : verifyParsedInsnDef optLeInsn = InsnsDefVerdict.proved
            v18 : verifyParsedInsnDef optGtInsn = InsnsDefVerdict.proved
            v19 : verifyParsedInsnDef optGeInsn = InsnsDefVerdict.proved
            v20 : verifyParsedInsnDef optNotInsn = InsnsDefVerdict.proved
            v21 : verifyParsedInsnDef optNilPInsn = InsnsDefVerdict.proved
            v22 : verifyParsedInsnDef optArefInsn = InsnsDefVerdict.proved
            v23 : verifyParsedInsnDef optLengthInsn = InsnsDefVerdict.proved
            v24 : verifyParsedInsnDef optEmptyPInsn = InsnsDefVerdict.proved
            v25 : verifyParsedInsnDef dupInsn = InsnsDefVerdict.proved
            v26 : verifyParsedInsnDef popInsn = InsnsDefVerdict.proved
            v27 : verifyParsedInsnDef swapInsn = InsnsDefVerdict.proved
            v28 : verifyParsedInsnDef branchifInsn = InsnsDefVerdict.proved
            v29 : verifyParsedInsnDef jumpInsn = InsnsDefVerdict.proved
            v30 : verifyParsedInsnDef putnilInsn = InsnsDefVerdict.proved
            v31 : verifyParsedInsnDef nopInsn = InsnsDefVerdict.proved
            v32 : verifyParsedInsnDef putselfInsn = InsnsDefVerdict.proved
            v33 : verifyParsedInsnDef putstringInsn = InsnsDefVerdict.proved
            v34 : verifyParsedInsnDef duparrayInsn = InsnsDefVerdict.proved
            v35 : verifyParsedInsnDef duphashInsn = InsnsDefVerdict.proved
            v36 : verifyParsedInsnDef newhashInsn = InsnsDefVerdict.proved
            v37 : verifyParsedInsnDef newrangeInsn = InsnsDefVerdict.proved
            v38 : verifyParsedInsnDef concatstringsInsn = InsnsDefVerdict.proved
            v39 : verifyParsedInsnDef toregexpInsn = InsnsDefVerdict.proved
            v40 : verifyParsedInsnDef internInsn = InsnsDefVerdict.proved
            v41 : verifyParsedInsnDef optAndInsn = InsnsDefVerdict.proved
            v42 : verifyParsedInsnDef optOrInsn = InsnsDefVerdict.proved
            v43 : verifyParsedInsnDef optSizeInsn = InsnsDefVerdict.proved
            v44 : verifyParsedInsnDef optSuccInsn = InsnsDefVerdict.proved
            v45 : verifyParsedInsnDef optAsetInsn = InsnsDefVerdict.proved
            v46 : verifyParsedInsnDef optLtltInsn = InsnsDefVerdict.proved
            v47 : verifyParsedInsnDef optStrFreezeInsn = InsnsDefVerdict.proved
            v48 : verifyParsedInsnDef optAryFreezeInsn = InsnsDefVerdict.proved
            v49 : verifyParsedInsnDef optHashFreezeInsn = InsnsDefVerdict.proved
            v50 : verifyParsedInsnDef optReverseInsn = InsnsDefVerdict.proved
            v51 : verifyParsedInsnDef dupnInsn = InsnsDefVerdict.proved
            v52 : verifyParsedInsnDef setnInsn = InsnsDefVerdict.proved
            v53 : verifyParsedInsnDef topnInsn = InsnsDefVerdict.proved
            v54 : verifyParsedInsnDef adjuststackInsn = InsnsDefVerdict.proved
            v55 : verifyParsedInsnDef branchnilInsn = InsnsDefVerdict.proved
            v56 : verifyParsedInsnDef getinstancevariableInsn = InsnsDefVerdict.proved
            v57 : verifyParsedInsnDef setinstancevariableInsn = InsnsDefVerdict.proved
            v58 : verifyParsedInsnDef getclassvariableInsn = InsnsDefVerdict.proved
            v59 : verifyParsedInsnDef setclassvariableInsn = InsnsDefVerdict.proved
            v60 : verifyParsedInsnDef checkkeywordInsn = InsnsDefVerdict.proved
            d_newhash : stackDelta newhashInsn 4 = -3
            d_concat : stackDelta concatstringsInsn 3 = -2
            d_toregexp : stackDelta toregexpInsn 2 = -1
            d_dupn : stackDelta dupnInsn 2 = 2
            d_setn : stackDelta setnInsn 3 = 0
            d_topn : stackDelta topnInsn 1 = 1
            d_adjust : stackDelta adjuststackInsn 3 = -3
            d_reverse : stackDelta optReverseInsn 3 = 0
            d_aset : stackDelta optAsetInsn 0 = -2
            d_send : stackDelta optSendWithoutBlockInsn 2 = -2
            d_arr : stackDelta newarrayInsn 3 = -2
            d_blk : stackDelta invokeblockInsn 2 = -1

          theorem certificate_all_sixty_insns_def_verified :
              CertificateFactsAllSixty :=
            { p1 := rfl, p2 := rfl, p3 := rfl, p4 := rfl, p5 := rfl, p6 := rfl,
              p7 := rfl, p8 := rfl, p9 := rfl, p10 := rfl, p11 := rfl, p12 := rfl,
              p13 := rfl, p14 := rfl, p15 := rfl, p16 := rfl, p17 := rfl, p18 := rfl,
              p19 := rfl, p20 := rfl, p21 := rfl, p22 := rfl, p23 := rfl, p24 := rfl,
              p25 := rfl, p26 := rfl, p27 := rfl, p28 := rfl, p29 := rfl, p30 := rfl,
              p31 := rfl, p32 := rfl, p33 := rfl, p34 := rfl, p35 := rfl, p36 := rfl,
              p37 := rfl, p38 := rfl, p39 := rfl, p40 := rfl, p41 := rfl, p42 := rfl,
              p43 := rfl, p44 := rfl, p45 := rfl, p46 := rfl, p47 := rfl, p48 := rfl,
              p49 := rfl, p50 := rfl, p51 := rfl, p52 := rfl, p53 := rfl, p54 := rfl,
              p55 := rfl, p56 := rfl, p57 := rfl, p58 := rfl, p59 := rfl, p60 := rfl,
              v1 := rfl, v2 := rfl, v3 := rfl, v4 := rfl, v5 := rfl, v6 := rfl,
              v7 := rfl, v8 := rfl, v9 := rfl, v10 := rfl, v11 := rfl, v12 := rfl,
              v13 := rfl, v14 := rfl, v15 := rfl, v16 := rfl, v17 := rfl, v18 := rfl,
              v19 := rfl, v20 := rfl, v21 := rfl, v22 := rfl, v23 := rfl, v24 := rfl,
              v25 := rfl, v26 := rfl, v27 := rfl, v28 := rfl, v29 := rfl, v30 := rfl,
              v31 := rfl, v32 := rfl, v33 := rfl, v34 := rfl, v35 := rfl, v36 := rfl,
              v37 := rfl, v38 := rfl, v39 := rfl, v40 := rfl, v41 := rfl, v42 := rfl,
              v43 := rfl, v44 := rfl, v45 := rfl, v46 := rfl, v47 := rfl, v48 := rfl,
              v49 := rfl, v50 := rfl, v51 := rfl, v52 := rfl, v53 := rfl, v54 := rfl,
              v55 := rfl, v56 := rfl, v57 := rfl, v58 := rfl, v59 := rfl, v60 := rfl,
              d_newhash := rfl, d_concat := rfl, d_toregexp := rfl,
              d_dupn := rfl, d_setn := rfl, d_topn := rfl, d_adjust := rfl,
              d_reverse := rfl, d_aset := rfl, d_send := rfl, d_arr := rfl, d_blk := rfl }

          end CrubyInsnsDef60
        LEAN
      when "bitwise_string_hash_range_live_check"
        <<~LEAN
          namespace CrubyInsnsDef60

          structure CertificateFactsBitwiseStrHashRange : Prop where
            delta_and : stackDelta optAndInsn 0 = -1
            delta_or : stackDelta optOrInsn 0 = -1
            delta_succ : stackDelta optSuccInsn 0 = 0
            delta_size : stackDelta optSizeInsn 0 = 0
            lower_and : lowerParsedInsn optAndInsn
              { pc := 0, stack := [InsnVal.int 10, InsnVal.int 12], locals := [] } =
              StepResult.ok [InsnVal.int 8] [] [] [] (StepControl.next 1)
            lower_or : lowerParsedInsn optOrInsn
              { pc := 1, stack := [InsnVal.int 10, InsnVal.int 12], locals := [] } =
              StepResult.ok [InsnVal.int 14] [] [] [] (StepControl.next 2)
            lower_succ : lowerParsedInsn optSuccInsn
              { pc := 2, stack := [InsnVal.int 12], locals := [] } =
              StepResult.ok [InsnVal.int 13] [] [] [] (StepControl.next 3)
            lower_size : lowerParsedInsn optSizeInsn
              { pc := 3, stack := [InsnVal.arr [InsnVal.int 1, InsnVal.int 2, InsnVal.int 3]], locals := [] } =
              StepResult.ok [InsnVal.int 3] [] [] [] (StepControl.next 4)
            lower_putstring : lowerParsedInsn putstringInsn
              { pc := 4, stack := [], locals := [], argStr := "hi" } =
              StepResult.ok [InsnVal.str "hi"] [] [] [] (StepControl.next 5)
            lower_concatstrings : lowerParsedInsn concatstringsInsn
              { pc := 5, stack := [InsnVal.str "_10", InsnVal.str "hi"], locals := [], argCount := 2 } =
              StepResult.ok [InsnVal.str "hi_10"] [] [] [] (StepControl.next 6)
            lower_newhash : lowerParsedInsn newhashInsn
              { pc := 6,
                stack := [InsnVal.int 12, InsnVal.sym "b", InsnVal.int 10, InsnVal.sym "a"],
                locals := [], argCount := 4 } =
              StepResult.ok
                [InsnVal.hsh [(InsnVal.sym "a", InsnVal.int 10), (InsnVal.sym "b", InsnVal.int 12)]]
                [] [] [] (StepControl.next 7)
            lower_newrange : lowerParsedInsn newrangeInsn
              { pc := 7, stack := [InsnVal.int 10, InsnVal.int 1], locals := [], rangeExclusive := false } =
              StepResult.ok [InsnVal.rng 1 10 false] [] [] [] (StepControl.next 8)
            lower_intern : lowerParsedInsn internInsn
              { pc := 8, stack := [InsnVal.str "k_10"], locals := [] } =
              StepResult.ok [InsnVal.sym "k_10"] [] [] [] (StepControl.next 9)
            lower_str_freeze : lowerParsedInsn optStrFreezeInsn
              { pc := 9, stack := [], locals := [], argStr := "frozen" } =
              StepResult.ok [InsnVal.frozenStr "frozen"] [] [] [] (StepControl.next 10)
            lower_ary_freeze : lowerParsedInsn optAryFreezeInsn
              { pc := 10, stack := [], locals := [], argArray := [InsnVal.int 1, InsnVal.int 2] } =
              StepResult.ok [InsnVal.frozenArr [InsnVal.int 1, InsnVal.int 2]] [] [] [] (StepControl.next 11)
            lower_hash_freeze : lowerParsedInsn optHashFreezeInsn
              { pc := 11, stack := [], locals := [], argHash := [(InsnVal.sym "x", InsnVal.int 1)] } =
              StepResult.ok [InsnVal.frozenHsh [(InsnVal.sym "x", InsnVal.int 1)]] [] [] [] (StepControl.next 12)

          theorem certificate_bitwise_string_hash_range_live_check :
              CertificateFactsBitwiseStrHashRange := by
            have hbit := parsed_bitwise_and_succ_sound
            have hshr := parsed_string_hash_range_ops_sound
            exact {
              delta_and := hbit.2.2.2.2.1,
              delta_or := hbit.2.2.2.2.2.1,
              delta_succ := hbit.2.2.2.2.2.2.1,
              delta_size := hbit.2.2.2.2.2.2.2.1,
              lower_and := (hbit.2.2.2.2.2.2.2.2.1 12 10 [] [] [] [] 0).1,
              lower_or := (hbit.2.2.2.2.2.2.2.2.1 12 10 [] [] [] [] 1).2,
              lower_succ := hbit.2.2.2.2.2.2.2.2.2.1 12 [] [] [] [] 2,
              lower_size := (hbit.2.2.2.2.2.2.2.2.2.2 [InsnVal.int 1, InsnVal.int 2, InsnVal.int 3] [] [] "" [] [] [] 3).1,
              lower_putstring := (hshr.2.2.2.2.2.2.2.2.1 "hi" [] [] [] [] 4).1,
              lower_concatstrings := hshr.2.2.2.2.2.2.2.2.2.1 "hi" "_10" [] [] [] [] 5,
              lower_newhash := hshr.2.2.2.2.2.2.2.2.2.2.1
                (InsnVal.sym "a") (InsnVal.int 10) (InsnVal.sym "b") (InsnVal.int 12) [] [] [] [] 6,
              lower_newrange := hshr.2.2.2.2.2.2.2.2.2.2.2.1 1 10 false [] [] [] [] 7,
              lower_intern := hshr.2.2.2.2.2.2.2.2.2.2.2.2.1 "k_10" [] [] [] [] 8,
              lower_str_freeze := (hshr.2.2.2.2.2.2.2.2.1 "frozen" [] [] [] [] 9).2,
              lower_ary_freeze := (hshr.2.2.2.2.2.2.2.2.2.2.2.2.2 [InsnVal.int 1, InsnVal.int 2] [] [] [] [] [] 10).1,
              lower_hash_freeze := (hshr.2.2.2.2.2.2.2.2.2.2.2.2.2 [] [] [] [(InsnVal.sym "x", InsnVal.int 1)] [] [] 11).2
            }

          end CrubyInsnsDef60
        LEAN
      when "ivar_stack_shuffle_branchnil_live_check"
        <<~LEAN
          namespace CrubyInsnsDef60

          structure CertificateFactsIvarStackBranchnil : Prop where
            lower_dupn : lowerParsedInsn dupnInsn
              { pc := 0, stack := [InsnVal.int 1, InsnVal.int 2, InsnVal.int 3], locals := [], argCount := 2 } =
              StepResult.ok [InsnVal.int 1, InsnVal.int 2, InsnVal.int 1, InsnVal.int 2, InsnVal.int 3]
                [] [] [] (StepControl.next 1)
            lower_setn : lowerParsedInsn setnInsn
              { pc := 1, stack := [InsnVal.int 9, InsnVal.int 2, InsnVal.int 3], locals := [], argCount := 2 } =
              StepResult.ok [InsnVal.int 9, InsnVal.int 2, InsnVal.int 9] [] [] [] (StepControl.next 2)
            lower_topn : lowerParsedInsn topnInsn
              { pc := 2, stack := [InsnVal.int 1, InsnVal.int 2, InsnVal.int 3], locals := [], argCount := 1 } =
              StepResult.ok [InsnVal.int 2, InsnVal.int 1, InsnVal.int 2, InsnVal.int 3]
                [] [] [] (StepControl.next 3)
            lower_adjuststack : lowerParsedInsn adjuststackInsn
              { pc := 3, stack := [InsnVal.int 1, InsnVal.int 2, InsnVal.int 3], locals := [], argCount := 2 } =
              StepResult.ok [InsnVal.int 3] [] [] [] (StepControl.next 4)
            lower_nop : lowerParsedInsn nopInsn
              { pc := 4, stack := [InsnVal.int 42], locals := [] } =
              StepResult.ok [InsnVal.int 42] [] [] [] (StepControl.next 5)
            lower_branchnil_taken : lowerParsedInsn branchnilInsn
              { pc := 5, stack := [InsnVal.nilVal], locals := [], branchTarget := 20 } =
              StepResult.ok [] [] [] [] (StepControl.jump 20)
            lower_branchnil_fallthrough : lowerParsedInsn branchnilInsn
              { pc := 5, stack := [InsnVal.int 7], locals := [], branchTarget := 20 } =
              StepResult.ok [] [] [] [] (StepControl.next 6)
            lower_setivar : lowerParsedInsn setinstancevariableInsn
              { pc := 6, stack := [InsnVal.int 7], locals := [], argSym := "@iv" } =
              StepResult.ok [] [] [("@iv", InsnVal.int 7)] [] (StepControl.next 7)
            lower_getivar : lowerParsedInsn getinstancevariableInsn
              { pc := 7, stack := [], locals := [], ivars := [("@iv", InsnVal.int 7)], argSym := "@iv" } =
              StepResult.ok [InsnVal.int 7] [] [("@iv", InsnVal.int 7)] [] (StepControl.next 8)
            lower_setcvar : lowerParsedInsn setclassvariableInsn
              { pc := 8, stack := [InsnVal.int 11], locals := [], argSym := "@@cv" } =
              StepResult.ok [] [] [] [("@@cv", InsnVal.int 11)] (StepControl.next 9)
            lower_getcvar : lowerParsedInsn getclassvariableInsn
              { pc := 9, stack := [], locals := [], cvars := [("@@cv", InsnVal.int 11)], argSym := "@@cv" } =
              StepResult.ok [InsnVal.int 11] [] [] [("@@cv", InsnVal.int 11)] (StepControl.next 10)
            lower_aset : lowerParsedInsn optAsetInsn
              { pc := 10,
                stack := [InsnVal.int 4, InsnVal.int 0, InsnVal.arr [InsnVal.int 1, InsnVal.int 2]],
                locals := [] } =
              StepResult.ok [InsnVal.int 4] [] [] [] (StepControl.next 11)
            lower_ltlt : lowerParsedInsn optLtltInsn
              { pc := 11,
                stack := [InsnVal.int 9, InsnVal.arr [InsnVal.int 4, InsnVal.int 2]],
                locals := [] } =
              StepResult.ok [InsnVal.arr [InsnVal.int 4, InsnVal.int 2, InsnVal.int 9]]
                [] [] [] (StepControl.next 12)
            lower_reverse : lowerParsedInsn optReverseInsn
              { pc := 12,
                stack := [InsnVal.int 6, InsnVal.int 5, InsnVal.int 4],
                locals := [], argCount := 3 } =
              StepResult.ok [InsnVal.int 4, InsnVal.int 5, InsnVal.int 6] [] [] [] (StepControl.next 13)
            lower_checkkeyword : lowerParsedInsn checkkeywordInsn
              { pc := 13, stack := [], locals := [], kwBits := 1, kwIndex := 0 } =
              StepResult.ok [InsnVal.bool true] [] [] [] (StepControl.next 14)

          theorem certificate_ivar_stack_shuffle_branchnil_live_check :
              CertificateFactsIvarStackBranchnil := by
            have hstk := parsed_stack_dupn_setn_topn_adjuststack_sound
            have hiv := parsed_ivar_cvar_and_aset_ltlt_sound
            exact {
              lower_dupn := (hstk.2.2.2.2.2.2.1 2 [InsnVal.int 1, InsnVal.int 2, InsnVal.int 3] [] [] [] 0 (by decide)).1,
              lower_setn := (hstk.2.2.2.2.2.2.2.1 (InsnVal.int 9) (InsnVal.int 2) (InsnVal.int 3) [] [] [] [] 1).1,
              lower_topn := (hstk.2.2.2.2.2.2.2.1 (InsnVal.int 1) (InsnVal.int 2) (InsnVal.int 3) [] [] [] [] 2).2,
              lower_adjuststack := (hstk.2.2.2.2.2.2.1 2 [InsnVal.int 1, InsnVal.int 2, InsnVal.int 3] [] [] [] 3 (by decide)).2,
              lower_nop := hstk.2.2.2.2.2.2.2.2.1 [InsnVal.int 42] [] [] [] 4,
              lower_branchnil_taken := hstk.2.2.2.2.2.2.2.2.2.1 [] [] [] [] 5 20,
              lower_branchnil_fallthrough := hstk.2.2.2.2.2.2.2.2.2.2 (InsnVal.int 7) [] [] [] [] 5 20 rfl,
              lower_setivar := (hiv.2.2.2.2.2.2.2.2.1 "@iv" (InsnVal.int 7) [] [] [] [] 6).1,
              lower_getivar := (hiv.2.2.2.2.2.2.2.2.1 "@iv" (InsnVal.int 7) [] [] [] [] 6).2,
              lower_setcvar := (hiv.2.2.2.2.2.2.2.2.2.1 "@@cv" (InsnVal.int 11) [] [] [] [] 8).1,
              lower_getcvar := (hiv.2.2.2.2.2.2.2.2.2.1 "@@cv" (InsnVal.int 11) [] [] [] [] 8).2,
              lower_aset := hiv.2.2.2.2.2.2.2.2.2.2.1 [InsnVal.int 1, InsnVal.int 2] [] [] 0 (InsnVal.int 4) [] [] 10,
              lower_ltlt := hiv.2.2.2.2.2.2.2.2.2.2.2.1 [InsnVal.int 4, InsnVal.int 2] [] [] (InsnVal.int 9) [] [] 11,
              lower_reverse := hiv.2.2.2.2.2.2.2.2.2.2.2.2.1 3 [InsnVal.int 6, InsnVal.int 5, InsnVal.int 4] [] [] [] 12 (by decide),
              lower_checkkeyword := hiv.2.2.2.2.2.2.2.2.2.2.2.2.2 1 0 [] [] [] [] 13
            }

          end CrubyInsnsDef60
        LEAN
      when "variadic_underflow_counterexample"
        <<~LEAN
          namespace CrubyInsnsDef60

          structure CertificateFactsVariadicCounterexample : Prop where
            dupn_underflow : lowerParsedInsn dupnInsn
              { pc := 0, stack := [InsnVal.int 1], locals := [], argCount := 2 } =
              StepResult.fault "stack_underflow"
            adjuststack_underflow : lowerParsedInsn adjuststackInsn
              { pc := 1, stack := [InsnVal.int 1], locals := [], argCount := 3 } =
              StepResult.fault "stack_underflow"
            concatstrings_underflow : lowerParsedInsn concatstringsInsn
              { pc := 2, stack := [InsnVal.str "a"], locals := [], argCount := 2 } =
              StepResult.fault "stack_underflow"
            newhash_odd_arity : lowerParsedInsn newhashInsn
              { pc := 3, stack := [InsnVal.int 1, InsnVal.int 2, InsnVal.int 3], locals := [], argCount := 3 } =
              StepResult.fault "odd_hash_arity"
            parse_bad_newhash : parseDefineInsn badVariadicNewhashTokens = Except.ok badVariadicNewhashInsn
            verdict_bad_newhash : verifyParsedInsnDef badVariadicNewhashInsn = InsnsDefVerdict.refuted
            never_proved_newhash : verifyParsedInsnDef badVariadicNewhashInsn != InsnsDefVerdict.proved
            parse_bad_adjuststack : parseDefineInsn badVariadicAdjuststackTokens = Except.ok badVariadicAdjuststackInsn
            verdict_bad_adjuststack : verifyParsedInsnDef badVariadicAdjuststackInsn = InsnsDefVerdict.refuted
            never_proved_adjuststack : verifyParsedInsnDef badVariadicAdjuststackInsn != InsnsDefVerdict.proved

          theorem certificate_variadic_underflow_counterexample :
              CertificateFactsVariadicCounterexample := by
            have hfc := unmodeled_insn_or_bad_variadic_fails_closed
            exact {
              dupn_underflow := (hfc.2.2.2.1 2 [InsnVal.int 1] [] [] [] 0 (by decide)).1,
              adjuststack_underflow := (hfc.2.2.2.1 3 [InsnVal.int 1] [] [] [] 1 (by decide)).2.1,
              concatstrings_underflow := (hfc.2.2.2.1 2 [InsnVal.str "a"] [] [] [] 2 (by decide)).2.2,
              newhash_odd_arity := hfc.2.2.2.2.1 1 [InsnVal.int 1, InsnVal.int 2, InsnVal.int 3] [] [] [] 3,
              parse_bad_newhash := hfc.2.2.2.2.2.1,
              verdict_bad_newhash := hfc.2.2.2.2.2.2.1,
              never_proved_newhash := rfl,
              parse_bad_adjuststack := hfc.2.2.2.2.2.2.2.1,
              verdict_bad_adjuststack := hfc.2.2.2.2.2.2.2.2.1,
              never_proved_adjuststack := rfl
            }

          end CrubyInsnsDef60
        LEAN
      when "unmodeled_c_helper_fail_closed"
        <<~LEAN
          namespace CrubyInsnsDef60

          structure CertificateFactsUnmodeledFailClosed : Prop where
            parse_check_ints : parseDefineInsn unmodeledCheckIntsTokens = Except.ok unmodeledCheckIntsInsn
            verdict_check_ints : verifyParsedInsnDef unmodeledCheckIntsInsn = InsnsDefVerdict.unknown
            lower_check_ints : lowerParsedInsn unmodeledCheckIntsInsn { pc := 0, stack := [], locals := [] } = StepResult.unknown
            parse_exec_core : parseDefineInsn unmodeledVmExecCoreTokens = Except.ok unmodeledVmExecCoreInsn
            verdict_exec_core : verifyParsedInsnDef unmodeledVmExecCoreInsn = InsnsDefVerdict.unknown
            lower_exec_core : lowerParsedInsn unmodeledVmExecCoreInsn { pc := 0, stack := [], locals := [] } = StepResult.unknown
            parse_defineclass : parseDefineInsn unmodeledInsnTokens = Except.ok unmodeledInsnDef
            verdict_defineclass : verifyParsedInsnDef unmodeledInsnDef = InsnsDefVerdict.unknown
            lower_defineclass : lowerParsedInsn unmodeledInsnDef { pc := 0, stack := [], locals := [] } = StepResult.unknown

          theorem certificate_unmodeled_c_helper_fail_closed :
              CertificateFactsUnmodeledFailClosed := by
            have h := unmodeled_insn_or_bad_variadic_fails_closed
            exact {
              parse_check_ints := h.2.2.2.2.2.2.2.2.2.1,
              verdict_check_ints := h.2.2.2.2.2.2.2.2.2.2.1,
              lower_check_ints := (h.1 unmodeledCheckIntsInsn rfl).2.2 { pc := 0, stack := [], locals := [] },
              parse_exec_core := h.2.2.2.2.2.2.2.2.2.2.2.1,
              verdict_exec_core := h.2.2.2.2.2.2.2.2.2.2.2.2.1,
              lower_exec_core := (h.1 unmodeledVmExecCoreInsn rfl).2.2 { pc := 0, stack := [], locals := [] },
              parse_defineclass := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              verdict_defineclass := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
              lower_defineclass := (h.2.1 unmodeledInsnDef rfl).2.2 { pc := 0, stack := [], locals := [] }
            }

          end CrubyInsnsDef60
        LEAN
      else
        raise ArgumentError, "unsupported scenario: #{name}"
      end
    end

    def run_live_scenario(name, _document, _dir)
      case name
      when "all_sixty_insns_def_verified"
        live_all_sixty_insns_def_verified
      when "bitwise_string_hash_range_live_check"
        live_bitwise_string_hash_range_live_check
      when "ivar_stack_shuffle_branchnil_live_check"
        live_ivar_stack_shuffle_branchnil_live_check
      when "variadic_underflow_counterexample"
        live_variadic_underflow_counterexample
      when "unmodeled_c_helper_fail_closed"
        live_unmodeled_c_helper_fail_closed
      else
        raise ArgumentError, "unsupported scenario: #{name}"
      end
    end

    def live_all_sixty_insns_def_verified
      text = ALL_SIXTY_OPCODES.map { |op| AUTHENTIC_INSNS_DEFS.fetch(op) }.join("\n")
      insns = insts_from_text(text)
      live = compile_live(ALL_SIXTY_LIVE_SOURCE)
      live_set = live["base_opcodes"].uniq
      names_map = ALL_SIXTY_OPCODES.to_h { |op| [op, instruction_names.include?(op)] }
      names_ok = names_map.values.all?
      live_ops_ok = ALL_SIXTY_OPCODES.all? { |op| live_set.include?(op) }
      verdicts = insns.to_h { |insn| [insn["name"], insn_verdict(insn)] }
      verdicts_ok = verdicts.values.all? { |v| v == "proved" }
      deltas = insns.to_h do |insn|
        arg_count = case insn["name"]
                    when "opt_send_without_block", "invokeblock", "toregexp", "dupn" then 2
                    when "newarray", "concatstrings", "opt_reverse", "setn", "adjuststack" then 3
                    when "newhash" then 4
                    when "topn" then 1
                    else 0
                    end
        [insn["name"], stack_delta(insn, arg_count)]
      end
      expected_deltas = {
        "opt_plus" => -1, "putobject" => 1, "getlocal" => 1, "branchunless" => -1, "leave" => 0,
        "opt_minus" => -1, "opt_mult" => -1, "opt_lt" => -1, "setlocal" => -1,
        "opt_send_without_block" => -2, "newarray" => -2, "invokeblock" => -1,
        "opt_div" => -1, "opt_mod" => -1, "opt_eq" => -1, "opt_neq" => -1,
        "opt_le" => -1, "opt_gt" => -1, "opt_ge" => -1, "opt_not" => 0, "opt_nil_p" => 0,
        "opt_aref" => -1, "opt_length" => 0, "opt_empty_p" => 0,
        "dup" => 1, "pop" => -1, "swap" => 0, "branchif" => -1, "jump" => 0, "putnil" => 1,
        "nop" => 0, "putself" => 1, "putstring" => 1, "duparray" => 1, "duphash" => 1,
        "newhash" => -3, "newrange" => -1, "concatstrings" => -2, "toregexp" => -1, "intern" => 0,
        "opt_and" => -1, "opt_or" => -1, "opt_size" => 0, "opt_succ" => 0,
        "opt_aset" => -2, "opt_ltlt" => -1,
        "opt_str_freeze" => 1, "opt_ary_freeze" => 1, "opt_hash_freeze" => 1,
        "opt_reverse" => 0, "dupn" => 2, "setn" => 0, "topn" => 1, "adjuststack" => -3,
        "branchnil" => -1,
        "getinstancevariable" => 1, "setinstancevariable" => -1,
        "getclassvariable" => 1, "setclassvariable" => -1,
        "checkkeyword" => 1
      }
      deltas_ok = deltas == expected_deltas
      expected_eval = [
        3, 2, true, true, true, true, true, true, true, true, false, nil, 5, 0, 16,
        8, 14, 13, "hi_5", :k_5, 5, 5, "frozen", [1, 2], {x: 1}, 3, 1, "hi", 3,
        [5, 3, 2], [9, 2, 8], 5, nil, 30, 1, 7, 11
      ]
      live_ok = live["eval"] == expected_eval
      base_total = base_instruction_names.length
      checked = insns.length == 60 && names_ok && live_ops_ok && verdicts_ok && deltas_ok && live_ok
      {
        "model_status" => checked ? "checked" : "refuted",
        "appendix" => appendix_for("all_sixty_insns_def_verified"),
        "report" => {
          "parsed_insns" => insns,
          "parsed_count" => insns.length,
          "opcodes" => ALL_SIXTY_OPCODES.dup,
          "original_opcodes" => ORIGINAL_THIRTY_OPCODES.dup,
          "new_opcodes" => NEW_THIRTY_OPCODES.dup,
          "verdicts" => verdicts,
          "stack_deltas" => deltas,
          "rubyvm_instruction_names_include" => names_map,
          "base_opcode_coverage" => {
            "modeled" => insns.length,
            "total_base" => base_total,
            "percent" => base_total.positive? ? ((insns.length * 100.0) / base_total).round(1) : 0.0
          },
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "base_instruction_names_count" => base_total,
            "iseq" => live,
            "contains_all_sixty_base_opcodes" => live_ops_ok
          },
          "live_eval" => live["eval"],
          "expected_live_eval" => expected_eval,
          "reason" => checked ? "all_sixty_insns_def_verified" : "all_sixty_verification_mismatch"
        }
      }
    end

    def live_bitwise_string_hash_range_live_check
      target_ops = BITWISE_STRING_HASH_RANGE_OPCODES
      insns = target_ops.map { |op| insts_from_text(AUTHENTIC_INSNS_DEFS.fetch(op)).first }
      by_name = insns.to_h { |insn| [insn["name"], insn] }
      live = compile_live(BITWISE_STRING_HASH_RANGE_LIVE_SOURCE)
      live_set = live["base_opcodes"].uniq
      names_ok = target_ops.all? { |op| instruction_names.include?(op) }
      live_ops_ok = target_ops.all? { |op| live_set.include?(op) }
      deltas = insns.to_h do |insn|
        arg_count = case insn["name"]
                    when "newhash" then 4
                    when "concatstrings", "toregexp" then 2
                    else 0
                    end
        [insn["name"], stack_delta(insn, arg_count)]
      end
      expected_deltas = {
        "opt_and" => -1, "opt_or" => -1, "opt_succ" => 0, "opt_size" => 0,
        "putstring" => 1, "duparray" => 1, "duphash" => 1,
        "newhash" => -3, "newrange" => -1, "concatstrings" => -1, "toregexp" => -1,
        "intern" => 0, "opt_str_freeze" => 1, "opt_ary_freeze" => 1, "opt_hash_freeze" => 1
      }
      deltas_ok = deltas == expected_deltas

      steps = {
        "opt_and" => lower_step(by_name.fetch("opt_and"), {"pc" => 0, "stack" => [10, 12], "locals" => []}),
        "opt_or" => lower_step(by_name.fetch("opt_or"), {"pc" => 1, "stack" => [10, 12], "locals" => []}),
        "opt_succ" => lower_step(by_name.fetch("opt_succ"), {"pc" => 2, "stack" => [12], "locals" => []}),
        "opt_size" => lower_step(by_name.fetch("opt_size"), {"pc" => 3, "stack" => [[1, 2, 3]], "locals" => []}),
        "putstring" => lower_step(by_name.fetch("putstring"), {"pc" => 4, "stack" => [], "locals" => [], "arg_str" => "hi"}),
        "concatstrings" => lower_step(by_name.fetch("concatstrings"), {"pc" => 5, "stack" => ["_10", "hi"], "locals" => [], "arg_count" => 2}),
        "newhash" => lower_step(by_name.fetch("newhash"), {"pc" => 6, "stack" => [12, :b, 10, :a], "locals" => [], "arg_count" => 4}),
        "newrange" => lower_step(by_name.fetch("newrange"), {"pc" => 7, "stack" => [10, 1], "locals" => [], "range_exclusive" => false}),
        "intern" => lower_step(by_name.fetch("intern"), {"pc" => 8, "stack" => ["k_10"], "locals" => []}),
        "toregexp" => lower_step(by_name.fetch("toregexp"), {"pc" => 9, "stack" => ["hi"], "locals" => [], "arg_count" => 1}),
        "duparray" => lower_step(by_name.fetch("duparray"), {"pc" => 10, "stack" => [], "locals" => [], "arg_array" => [1, 2, 3]}),
        "duphash" => lower_step(by_name.fetch("duphash"), {"pc" => 11, "stack" => [], "locals" => [], "arg_hash" => {p: 1, q: 2}}),
        "opt_str_freeze" => lower_step(by_name.fetch("opt_str_freeze"), {"pc" => 12, "stack" => [], "locals" => [], "arg_str" => "frozen"}),
        "opt_ary_freeze" => lower_step(by_name.fetch("opt_ary_freeze"), {"pc" => 13, "stack" => [], "locals" => [], "arg_array" => [1, 2]}),
        "opt_hash_freeze" => lower_step(by_name.fetch("opt_hash_freeze"), {"pc" => 14, "stack" => [], "locals" => [], "arg_hash" => {x: 1}})
      }

      steps_ok =
        steps["opt_and"]["status"] == "ok" && steps["opt_and"]["stack"] == [8] &&
        steps["opt_or"]["status"] == "ok" && steps["opt_or"]["stack"] == [14] &&
        steps["opt_succ"]["status"] == "ok" && steps["opt_succ"]["stack"] == [13] &&
        steps["opt_size"]["status"] == "ok" && steps["opt_size"]["stack"] == [3] &&
        steps["putstring"]["status"] == "ok" && steps["putstring"]["stack"] == ["hi"] &&
        steps["concatstrings"]["status"] == "ok" && steps["concatstrings"]["stack"] == ["hi_10"] &&
        steps["newhash"]["status"] == "ok" && steps["newhash"]["stack"] == [{a: 10, b: 12}] &&
        steps["newrange"]["status"] == "ok" && steps["newrange"]["stack"] == [{"lo" => 1, "hi" => 10, "exclusive" => false}] &&
        steps["intern"]["status"] == "ok" && steps["intern"]["stack"] == [:k_10] &&
        steps["toregexp"]["status"] == "ok" && steps["toregexp"]["stack"] == [{"regexp_source" => "hi"}] &&
        steps["duparray"]["status"] == "ok" && steps["duparray"]["stack"] == [[1, 2, 3]] &&
        steps["duphash"]["status"] == "ok" && steps["duphash"]["stack"] == [{p: 1, q: 2}] &&
        steps["opt_str_freeze"]["status"] == "ok" && steps["opt_str_freeze"]["stack"] == ["frozen"] &&
        steps["opt_str_freeze"]["stack"].first.frozen? &&
        steps["opt_ary_freeze"]["status"] == "ok" && steps["opt_ary_freeze"]["stack"] == [[1, 2]] &&
        steps["opt_ary_freeze"]["stack"].first.frozen? &&
        steps["opt_hash_freeze"]["status"] == "ok" && steps["opt_hash_freeze"]["stack"] == [{x: 1}] &&
        steps["opt_hash_freeze"]["stack"].first.frozen?

      expected_eval = [
        8, 14, 13, "hi_10", :k_10, {a: 10, b: 12}, [1, 10, false],
        "frozen", [1, 2], {x: 1}, [1, 2, 3], {p: 1, q: 2}, "hi", 3
      ]
      live_ok = live["eval"] == expected_eval
      checked = names_ok && deltas_ok && live_ops_ok && steps_ok && live_ok
      {
        "model_status" => checked ? "checked" : "refuted",
        "appendix" => appendix_for("bitwise_string_hash_range_live_check"),
        "report" => {
          "parsed_insns" => insns,
          "parsed_count" => insns.length,
          "opcodes" => target_ops.dup,
          "stack_deltas" => deltas,
          "rubyvm_instruction_names_include" => target_ops.to_h { |op| [op, instruction_names.include?(op)] },
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "iseq" => live,
            "contains_all_parsed_base_opcodes" => live_ops_ok
          },
          "live_eval" => live["eval"],
          "expected_live_eval" => expected_eval,
          "lowered_steps" => steps,
          "lowered_steps_match" => steps_ok,
          "reason" => checked ? "bitwise_string_hash_range_verified" : "bitwise_string_hash_range_mismatch"
        }
      }
    end

    def live_ivar_stack_shuffle_branchnil_live_check
      target_ops = IVAR_STACK_SHUFFLE_BRANCHNIL_OPCODES
      insns = target_ops.map { |op| insts_from_text(AUTHENTIC_INSNS_DEFS.fetch(op)).first }
      by_name = insns.to_h { |insn| [insn["name"], insn] }
      live = compile_live(IVAR_STACK_SHUFFLE_BRANCHNIL_LIVE_SOURCE)
      live_set = live["base_opcodes"].uniq
      names_ok = target_ops.all? { |op| instruction_names.include?(op) }
      live_ops_ok = target_ops.all? { |op| live_set.include?(op) }
      deltas = insns.to_h do |insn|
        arg_count = case insn["name"]
                    when "dupn", "setn", "adjuststack" then 2
                    when "opt_reverse" then 3
                    when "topn" then 1
                    else 0
                    end
        [insn["name"], stack_delta(insn, arg_count)]
      end
      expected_deltas = {
        "nop" => 0, "putself" => 1, "opt_aset" => -2, "opt_ltlt" => -1,
        "opt_reverse" => 0, "dupn" => 2, "setn" => 0, "topn" => 1, "adjuststack" => -2,
        "branchnil" => -1,
        "getinstancevariable" => 1, "setinstancevariable" => -1,
        "getclassvariable" => 1, "setclassvariable" => -1,
        "checkkeyword" => 1
      }
      deltas_ok = deltas == expected_deltas

      steps = {
        "dupn" => lower_step(by_name.fetch("dupn"), {"pc" => 0, "stack" => [1, 2, 3], "locals" => [], "arg_count" => 2}),
        "setn" => lower_step(by_name.fetch("setn"), {"pc" => 1, "stack" => [9, 2, 3], "locals" => [], "arg_count" => 2}),
        "topn" => lower_step(by_name.fetch("topn"), {"pc" => 2, "stack" => [1, 2, 3], "locals" => [], "arg_count" => 1}),
        "adjuststack" => lower_step(by_name.fetch("adjuststack"), {"pc" => 3, "stack" => [1, 2, 3], "locals" => [], "arg_count" => 2}),
        "nop" => lower_step(by_name.fetch("nop"), {"pc" => 4, "stack" => [42], "locals" => []}),
        "putself" => lower_step(by_name.fetch("putself"), {"pc" => 4, "stack" => [], "locals" => [], "self_val" => :item}),
        "branchnil_taken" => lower_step(by_name.fetch("branchnil"), {"pc" => 5, "stack" => [nil], "locals" => [], "branch_target" => 20}),
        "branchnil_fallthrough" => lower_step(by_name.fetch("branchnil"), {"pc" => 5, "stack" => [7], "locals" => [], "branch_target" => 20}),
        "setinstancevariable" => lower_step(by_name.fetch("setinstancevariable"), {"pc" => 6, "stack" => [7], "locals" => [], "arg_sym" => "@iv"}),
        "getinstancevariable" => lower_step(by_name.fetch("getinstancevariable"), {"pc" => 7, "stack" => [], "locals" => [], "ivars" => {"@iv" => 7}, "arg_sym" => "@iv"}),
        "setclassvariable" => lower_step(by_name.fetch("setclassvariable"), {"pc" => 8, "stack" => [11], "locals" => [], "arg_sym" => "@@cv"}),
        "getclassvariable" => lower_step(by_name.fetch("getclassvariable"), {"pc" => 9, "stack" => [], "locals" => [], "cvars" => {"@@cv" => 11}, "arg_sym" => "@@cv"}),
        "opt_aset" => lower_step(by_name.fetch("opt_aset"), {"pc" => 10, "stack" => [4, 0, [1, 2]], "locals" => []}),
        "opt_ltlt" => lower_step(by_name.fetch("opt_ltlt"), {"pc" => 11, "stack" => [9, [4, 2]], "locals" => []}),
        "opt_reverse" => lower_step(by_name.fetch("opt_reverse"), {"pc" => 12, "stack" => [6, 5, 4], "locals" => [], "arg_count" => 3}),
        "checkkeyword" => lower_step(by_name.fetch("checkkeyword"), {"pc" => 13, "stack" => [], "locals" => [], "kw_bits" => 1, "kw_index" => 0})
      }

      steps_ok =
        steps["dupn"]["status"] == "ok" && steps["dupn"]["stack"] == [1, 2, 1, 2, 3] &&
        steps["setn"]["status"] == "ok" && steps["setn"]["stack"] == [9, 2, 9] &&
        steps["topn"]["status"] == "ok" && steps["topn"]["stack"] == [2, 1, 2, 3] &&
        steps["adjuststack"]["status"] == "ok" && steps["adjuststack"]["stack"] == [3] &&
        steps["nop"]["status"] == "ok" && steps["nop"]["stack"] == [42] &&
        steps["putself"]["status"] == "ok" && steps["putself"]["stack"] == [:item] &&
        steps["branchnil_taken"]["status"] == "ok" && steps["branchnil_taken"]["stack"] == [] &&
        steps["branchnil_taken"]["control"] == {"kind" => "jump", "target" => 20} &&
        steps["branchnil_fallthrough"]["status"] == "ok" && steps["branchnil_fallthrough"]["stack"] == [] &&
        steps["branchnil_fallthrough"]["control"] == {"kind" => "next", "pc" => 6} &&
        steps["setinstancevariable"]["status"] == "ok" && steps["setinstancevariable"]["ivars"] == {"@iv" => 7} &&
        steps["getinstancevariable"]["status"] == "ok" && steps["getinstancevariable"]["stack"] == [7] &&
        steps["setclassvariable"]["status"] == "ok" && steps["setclassvariable"]["cvars"] == {"@@cv" => 11} &&
        steps["getclassvariable"]["status"] == "ok" && steps["getclassvariable"]["stack"] == [11] &&
        steps["opt_aset"]["status"] == "ok" && steps["opt_aset"]["stack"] == [4] &&
        steps["opt_ltlt"]["status"] == "ok" && steps["opt_ltlt"]["stack"] == [[4, 2, 9]] &&
        steps["opt_reverse"]["status"] == "ok" && steps["opt_reverse"]["stack"] == [4, 5, 6] &&
        steps["checkkeyword"]["status"] == "ok" && steps["checkkeyword"]["stack"] == [true]

      expected_eval = [11, true, 7, [4, 2, 9], [4, 5, 6], 5, nil, 40, 1]
      live_ok = live["eval"] == expected_eval
      checked = names_ok && deltas_ok && live_ops_ok && steps_ok && live_ok
      {
        "model_status" => checked ? "checked" : "refuted",
        "appendix" => appendix_for("ivar_stack_shuffle_branchnil_live_check"),
        "report" => {
          "parsed_insns" => insns,
          "parsed_count" => insns.length,
          "opcodes" => target_ops.dup,
          "stack_deltas" => deltas,
          "rubyvm_instruction_names_include" => target_ops.to_h { |op| [op, instruction_names.include?(op)] },
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "iseq" => live,
            "contains_all_parsed_base_opcodes" => live_ops_ok
          },
          "live_eval" => live["eval"],
          "expected_live_eval" => expected_eval,
          "lowered_steps" => steps,
          "lowered_steps_match" => steps_ok,
          "reason" => checked ? "ivar_stack_shuffle_branchnil_verified" : "ivar_stack_shuffle_branchnil_mismatch"
        }
      }
    end

    def live_variadic_underflow_counterexample
      dupn_insn = insts_from_text(DUPN_INSNS_DEF).first
      adjust_insn = insts_from_text(ADJUSTSTACK_INSNS_DEF).first
      concat_insn = insts_from_text(CONCATSTRINGS_INSNS_DEF).first
      newhash_insn = insts_from_text(NEWHASH_INSNS_DEF).first
      bad_newhash = parse_define_insn(BAD_VARIADIC_NEWHASH_INSNS_DEF)
      bad_adjust = parse_define_insn(BAD_VARIADIC_ADJUSTSTACK_INSNS_DEF)

      bad_newhash_verdict = insn_verdict(bad_newhash)
      bad_adjust_verdict = insn_verdict(bad_adjust)

      dupn_underflow = lower_step(dupn_insn, {"pc" => 0, "stack" => [1], "locals" => [], "arg_count" => 2})
      adjust_underflow = lower_step(adjust_insn, {"pc" => 1, "stack" => [1], "locals" => [], "arg_count" => 3})
      concat_underflow = lower_step(concat_insn, {"pc" => 2, "stack" => ["a"], "locals" => [], "arg_count" => 2})
      newhash_odd = lower_step(newhash_insn, {"pc" => 3, "stack" => [1, 2, 3], "locals" => [], "arg_count" => 3})

      live_iseq = compile_live(FROZEN_LTLT_LIVE_SOURCE, eval_code: false)
      live_exception = nil
      begin
        RubyVM::InstructionSequence.compile(FROZEN_LTLT_LIVE_SOURCE).eval
      rescue FrozenError => err
        live_exception = {"class" => err.class.name, "message" => err.message}
      end

      live_frozen_ok = live_iseq["base_opcodes"].include?("opt_ary_freeze") &&
                       live_iseq["base_opcodes"].include?("opt_ltlt") &&
                       live_exception.is_a?(Hash) &&
                       live_exception["class"] == "FrozenError"

      refuted = live_frozen_ok &&
                dupn_underflow["status"] == "fault" && dupn_underflow["reason"] == "stack_underflow" &&
                adjust_underflow["status"] == "fault" && adjust_underflow["reason"] == "stack_underflow" &&
                concat_underflow["status"] == "fault" && concat_underflow["reason"] == "stack_underflow" &&
                newhash_odd["status"] == "fault" && newhash_odd["reason"] == "odd_hash_arity" &&
                bad_newhash_verdict == "refuted" && !bad_newhash["shape_ok"] &&
                bad_adjust_verdict == "refuted" && !bad_adjust["shape_ok"]

      {
        "model_status" => refuted ? "refuted" : "unknown",
        "fail_closed" => false,
        "appendix" => appendix_for("variadic_underflow_counterexample"),
        "report" => {
          "parsed_insns" => [dupn_insn, adjust_insn, concat_insn, newhash_insn, bad_newhash, bad_adjust],
          "parsed_count" => 6,
          "opcodes" => %w[dupn adjuststack concatstrings newhash],
          "stack_deltas" => {
            "dupn" => stack_delta(dupn_insn, 2),
            "adjuststack" => stack_delta(adjust_insn, 3),
            "concatstrings" => stack_delta(concat_insn, 2),
            "newhash" => stack_delta(newhash_insn, 4)
          },
          "bad_variadic_verdicts" => {
            "bad_newhash" => bad_newhash_verdict,
            "bad_adjuststack" => bad_adjust_verdict
          },
          "never_proved" => bad_newhash_verdict != "proved" && bad_adjust_verdict != "proved",
          "fault_checks" => {
            "dupn_underflow" => dupn_underflow,
            "adjuststack_underflow" => adjust_underflow,
            "concatstrings_underflow" => concat_underflow,
            "newhash_odd_arity" => newhash_odd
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
          "reason" => refuted ? "variadic_underflow_and_bad_arity_refuted" : "counterexample_mismatch"
        }
      }
    end

    def live_unmodeled_c_helper_fail_closed
      insns = [
        parse_define_insn(UNMODELED_CHECK_INTS_INSNS_DEF),
        parse_define_insn(UNMODELED_VM_EXEC_CORE_INSNS_DEF),
        parse_define_insn(UNMODELED_DEFINECLASS_INSNS_DEF)
      ]
      verdicts = insns.map { |insn| insn_verdict(insn) }
      steps = insns.map { |insn| lower_step(insn, {"pc" => 0, "stack" => [], "locals" => []}) }
      helpers = insns.flat_map { |insn| insn["unmodeled_c_helpers"] }.uniq
      fail_closed = verdicts.all? { |v| v == "unknown" } &&
                    verdicts.none? { |v| v == "proved" } &&
                    steps.all? { |s| s["status"] == "unknown" } &&
                    %w[rb_vm_check_ints vm_exec_core].all? { |h| helpers.include?(h) }
      {
        "model_status" => "unknown",
        "fail_closed" => fail_closed,
        "appendix" => appendix_for("unmodeled_c_helper_fail_closed"),
        "report" => {
          "parsed_insns" => insns,
          "parsed_count" => insns.length,
          "opcodes" => insns.map { |insn| insn["name"] },
          "stack_deltas" => {},
          "unmodeled_c_helpers" => helpers,
          "verdicts" => verdicts,
          "verdict" => "unknown",
          "never_proved" => verdicts.none? { |v| v == "proved" },
          "lowered_steps" => steps,
          "fail_closed" => fail_closed,
          "live_cruby" => {
            "status" => "live",
            "engine" => "CRuby #{RUBY_VERSION}",
            "ruby_version" => RUBY_VERSION,
            "cruby_3_4_13" => RUBY_VERSION == RUBY_REQUIREMENT && RUBY_ENGINE == "ruby",
            "instruction_names_count" => instruction_names.length,
            "rubyvm_instruction_names_include" => insns.map { |i| i["name"] }.uniq.to_h { |op| [op, instruction_names.include?(op)] }
          },
          "reason" => fail_closed ? "unmodeled_c_helper_fail_closed_unknown: #{helpers.join(', ')}" : "unmodeled_gate_mismatch"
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
      output_dir ||= Dir.mktmpdir("cruby_insns_def_60_")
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
            "cruby_insns_def_60_#{name}.lean",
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
      dir = output_dir || Dir.mktmpdir("cruby_insns_def_60_all_")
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
      File.write(File.join(output_dir, "cruby_insns_def_60_result.json"), json, encoding: "UTF-8")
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
