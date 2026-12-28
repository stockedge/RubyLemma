# Deep Verification Expansion Plan (W188–W192)

`feat/vm-c-ext-monkeypatch-rails`（ベース: `main` `48790fea`、PR #308 マージ済み）

## 目的
「理論的に不可能（Rice の定理・規範ギャップ）」と「工学的に可能（閉世界・ソースあり・仕様明示のもとで形式意味論と refinement を組めば検証可能）」を厳密に分離し、以下の 4 領域について実行可能な Lean 4 形式意味論・カーネル証明・実ランタイム差分検証（CRuby 3.4.13 / `gcc` + `Fiddle 1.1.6` / `RubyVM::InstructionSequence` / Rails 8.0.5.2 ActiveRecord + SQLite3 2.6.0 WAL）および統合監査器を実装する。

## 作業分割（OpenCode Go 並列実行）

| 作業 ID | 領域 | ブランチ / Worktree | 所有ファイル | 検証対象（Lean + 実ランタイム） | `unknown` 境界（厳守） |
|---|---|---|---|---|---|
| **W188** | 閉世界 動的モンキーパッチ & BOP | `dv/w188-monkeypatch` (`../dv-w188-monkeypatch`) | `Rails/DeepMonkeyPatch.lean`, `lib/rails_formal/deep_monkey_patch.rb`, `tools/deep_monkey_patch.rb`, `test/deep_monkey_patch_test.rb` | 明示的 `MethodTable`・MRO (`singleton > prepend > class > include > super`)・`define_method`/`alias_method`/`remove_method`・Inline Cache 無効化・BOP 再定義フラグの 6 Lean 定理 + 実 CRuby 3.4.13 ライブ検証 + 未知外部 `eval` パッチ fail-closed | `unbounded_external_eval_patching`, `arbitrary_monkeypatch_equivalence`, `whole_program_unconditional_decision` |
| **W189** | ソースあり C 拡張 / FFI & Ruby C API | `dv/w189-cext-ffi` (`../dv-w189-cext-ffi`) | `Rails/DeepCExtFfi.lean`, `lib/rails_formal/deep_cext_ffi.rb`, `tools/deep_cext_ffi.rb`, `test/deep_cext_ffi_test.rb` | 制限 C AST + Ruby C API (`VALUE` Fixnum タグ往復、`RB_GC_GUARD` ルート保護、UAF 反例、配列境界安全、`rb_raise` 脱出クリーンアップ、ソース不在バイナリ fail-closed) の 6 Lean 定理 + 実 `gcc -shared` DLL コンパイル & CRuby `Fiddle 1.1.6` 実行検証 | `opaque_binary_shared_library`, `arbitrary_c_pointer_aliasing`, `os_kernel_and_hardware_syscalls` |
| **W190** | CRuby C VM (`insns.def`) 直接 C-to-YARV 精密化 | `dv/w190-cruby-cvm` (`../dv-w190-cruby-cvm`) | `Rails/DeepCrubyCVm.lean`, `lib/rails_formal/deep_cruby_cvm.rb`, `tools/deep_cruby_cvm.rb`, `test/deep_cruby_cvm_test.rb` | `insns.def` 相当 C VM 実装（`sp`/`pc`/`cfp`・算術/比較/分岐/局所変数/返却の明示 C ステップ）が抽象 YARV 意味論を精密化する 6 Lean 定理（スタック不変条件、単一/多段精密化、BOP 再定義フォールバック、スタック破損反例、未検証 C VM サブシステム fail-closed）+ 実 `RubyVM::InstructionSequence` 突合 | `full_cruby_c_codebase_unmodeled_subsystems`, `c_compiler_tcb_gcc_clang`, `gc_compaction_and_native_thread_gvl` |
| **W191** | 固定 Rails 8 全 7 層 Assume-Guarantee 合成検証 | `dv/w191-rails-fullstack` (`../dv-w191-rails-fullstack`) | `Rails/DeepRailsFullstack.lean`, `lib/rails_formal/deep_rails_fullstack.rb`, `tools/deep_rails_fullstack.rb`, `test/deep_rails_fullstack_test.rb` | Routing → Auth/CSRF → StrongParams → Controller Policy → ActiveRecord → SQLite WAL 制約+トリガ → Outbox 冪等ジョブの 7 層合成安全・認証/CSRF バイパス反例・マスアサインメント反例・DB トリガ防御・無仕様任意アプリ fail-closed の 6 Lean 定理 + 実 Rails 8.0.5.2 SQLite WAL 検証 | `arbitrary_unseen_rails_app_without_spec`, `unbounded_third_party_gem_internals`, `normative_business_intent_auto_approval` |
| **W192** | 統合監査器 & 回帰統合 | `feat/vm-c-ext-monkeypatch-rails` | `lib/rails_formal/deep_verification_audit.rb`, `tools/deep_verification_audit.rb`, `test/deep_verification_audit_test.rb`, `Rails.lean`, `README.md`, `GEN_RSPEC.md` | 全 4 モジュール・24 コア定理 `#print axioms`（標準公理のみ・禁止トークン 0）、`lake build LeanRuby Rails` 警告 0、4 領域ライブプローブ、全 `unknown` 境界厳守 | すべての数学的決定不能・規範ギャップ境界を厳密に `unknown` 維持 |
