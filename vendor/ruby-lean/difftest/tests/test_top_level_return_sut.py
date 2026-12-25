"""The model's top-level `return` is recorded the way the control wrapper records it.

`LeanSUT` reads `DIFFTEST_TOP_LEVEL_RETURN=1` from the desugar stage and must
rewrite `result_repr` to `<top-level-return>`, as `CRubyRunner` does. Otherwise
every program that returns at top level is a spurious disagreement.

`make difftest-test` builds the model before running this suite.
"""

from difftest.sut import LeanSUT

SUT = LeanSUT()


def test_top_level_return_matches_control_observation():
    obs = SUT.run('puts "before"\nreturn 7\nputs "after"\n')
    assert obs.stdout == "before\n"
    assert obs.result_repr == "<top-level-return>"
    assert obs.exception is None


def test_program_without_top_level_return_keeps_its_result():
    obs = SUT.run('puts "x"\n7\n')
    assert obs.stdout == "x\n"
    assert obs.result_repr == "7"
