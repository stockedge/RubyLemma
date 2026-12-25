require "minitest/autorun"
require "open3"

class LabVIEWTest < Minitest::Test
  DRIVER = <<~'LEAN'
    import ML50.LabVIEW
    open ML50.ExtendedIR.LabVIEW

    def main : IO Unit := do
      for (lo, hi) in ([(-10,10),(-11,9),(-9,11)] : List (Int32 × Int32)) do
       for v in ([-2147483648,-11,-10,-9,0,9,10,11,2147483647] : List Int32) do
        for p in [false,true] do
          for c in ([⟨false,0,"ok"⟩,⟨false,17,"sensor"⟩,⟨true,-4,"input"⟩] : List Cluster) do
            let some s := decode [.i32 v,.i32 lo,.i32 hi,.bit p,.cluster c]
              | throw (IO.userError "decode")
            for nodes in [[Node.upper,.lower],[.lower,.upper]] do
              let some (next,e) := run s nodes | throw (IO.userError "schedule")
              IO.println s!"{lo} {hi} {v} {p} {next} {e.status} {e.code} {e.source}"
    #eval main
  LEAN

  def evaluate(driver)
    out, err, status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: driver)
    assert status.success?, out + err
    out.lines.map(&:chomp)
  end

  def expected_rows
    expected = []
    [[-10,10],[-11,9],[-9,11]].product([-2**31, -11, -10, -9, 0, 9, 10, 11, 2**31-1],
      [false,true], ["false 0 ok", "false 17 sensor", "true -4 input"]
    ).each do |(low, high), value, previous, cluster|
      alarm = previous
      unless cluster.start_with?("true ")
        alarm = true if value >= high
        alarm = false if value <= low
      end
      2.times { expected << "#{low} #{high} #{value} #{previous} #{alarm} #{cluster}" }
    end
    expected
  end

  def test_schedules
    assert_equal expected_rows, evaluate(DRIVER)
  end

  def test_mutants
    model = File.read("formal/ML50/LabVIEW.lean", encoding: "UTF-8")
    # Omit dependent proofs so a compile error cannot count as a detected mutant.
    model = model.sub(/theorem correct.*?end ML50/m, "end ML50")
    [["s.high ≤ s.value", "s.high < s.value"],
     ["s.value ≤ s.low", "s.value < s.low"],
     ["if s.errorIn.status then", "if false then"]].each do |before, after|
      mutant = model.sub(before, after)
      refute_equal model, mutant
      observed = evaluate(DRIVER.sub("import ML50.LabVIEW") { mutant })
      assert_equal expected_rows.size, observed.size
      refute_equal expected_rows, observed
    end
  end
end
