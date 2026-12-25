# frozen_string_literal: true

require_relative "jvm_runtime"

module ML50
  module KotlinRuntime
    extend JvmRuntime
    module_function

    LOCK = File.expand_path("../../adapters/ml50/kotlin/packages.sha256", __dir__)
    LIB = "kotlin-stdlib-2.2.21.jar"
    FLAGS = %w[-Xmx384m -XX:ActiveProcessorCount=2 -cp].freeze
    COMPILER = %w[org.jetbrains.kotlin.cli.jvm.K2JVMCompiler -no-stdlib -no-reflect -Werror -jvm-target 21 -classpath].freeze
    Unavailable = JvmRuntime::Unavailable
    def label = "Kotlin"

    def root
      File.expand_path(ENV.fetch("ML50_KOTLIN", File.expand_path("../../.lake/kotlin137", __dir__)))
    end

    def commands(java, source, output)
      jars = self.jars
      lib = File.join(root, LIB)
      raise Unavailable, "missing pinned Kotlin standard library" unless jars.include?(lib)
      main = File.basename(source, ".kt") + "Kt"
      [[java, *FLAGS, jars.join(File::PATH_SEPARATOR), *COMPILER, lib, "-d", output, source],
       [java, "-Dfile.encoding=UTF-8", "-Dstdout.encoding=UTF-8", "-cp", [output, lib].join(File::PATH_SEPARATOR), main]]
    end

  end
end
