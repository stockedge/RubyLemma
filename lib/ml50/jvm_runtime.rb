# frozen_string_literal: true

require "digest"

module ML50
  module JvmRuntime
    class Unavailable < StandardError; end

    def jars
      File.readlines(self::LOCK, chomp: true).map do |line|
        hash, name = line.split
        path = File.join(root, name)
        raise Unavailable, "missing #{label} dependency #{name}" unless File.file?(path)
        raise Unavailable, "#{label} digest mismatch #{name}" unless Digest::SHA256.file(path).hexdigest == hash
        path
      end
    end

    def display(argv)
      argv.map do |arg|
        next arg unless arg.include?(root + "/")

        arg.gsub(root + "/", "<#{label.downcase}>/").tr(File::PATH_SEPARATOR, ":")
      end
    end
  end

  module ScalaRuntime
    extend JvmRuntime
    LOCK = File.expand_path("../../adapters/ml50/scala/packages.sha256", __dir__)

    def self.label = "Scala"

    def self.root
      File.expand_path(ENV.fetch("SCALA_JARS", File.expand_path("../../.lake/scala158", __dir__)))
    end

    def self.commands(java, source, output)
      paths = jars
      raise JvmRuntime::Unavailable, "incomplete Scala lock" unless paths.uniq.size == 9
      cp = paths.join(File::PATH_SEPARATOR)
      main = File.basename(source, ".scala")
      [[java, "-Xmx384m", "-XX:ActiveProcessorCount=2", "-cp", cp, "dotty.tools.dotc.Main",
        "-Werror", "-release", "21", "-classpath", cp, "-d", output, source],
       [java, "-Dfile.encoding=UTF-8", "-Dstdout.encoding=UTF-8", "-cp", [output, cp].join(File::PATH_SEPARATOR), main]]
    end
  end
end
