require "minitest/autorun"
require_relative "../tools/ml50_language_replay"

class LanguageReplayTest < Minitest::Test
  def test_observations_and_invalid_traces
    LanguageReplay::CASES.each_key do |id|
      path = File.join(LanguageReplay::ROOT,"audit/ml50-native-#{id}.json")
      record = JSON.parse(File.read(path,encoding:"UTF-8"))
      assert_equal id, record.fetch("issue")
      lines = record.fetch("log")
      assert_equal record.fetch("output_sha256"), LanguageReplay.validate(lines,id)
      assert_raises(RuntimeError) { LanguageReplay.validate(lines.drop(1),id) }
      duplicate = lines.dup
      duplicate[-1] = duplicate[-2]
      assert_raises(RuntimeError) { LanguageReplay.validate(duplicate,id) }
      swapped = lines.dup
      i = [143,153].include?(id) ? 2 : 1
      swapped[i] = swapped[i].sub(record.fetch("output_sha256"),"0" * 64)
      assert_raises(RuntimeError) { LanguageReplay.validate(swapped,id) }
      record.fetch("sha256").each do |file,hash|
        data = File.binread(File.join(LanguageReplay::ROOT,file)).gsub("\r\n","\n")
        assert_includes [data,data.gsub("\n","\r\n")].map { |s| Digest::SHA256.hexdigest(s) }, hash, file
      end
    end
  end
end
