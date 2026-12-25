#!/usr/bin/env bash
set -euo pipefail
echo "SCALA_JARS=$RUNNER_TEMP/scala" >> "$GITHUB_ENV"
mkdir "$RUNNER_TEMP/scala"
cd "$RUNNER_TEMP/scala"
curl --retry 2 -fsSO https://repo.maven.apache.org/maven2/org/scala-lang/scala3-compiler_3/3.3.6/scala3-compiler_3-3.3.6.jar
curl --retry 2 -fsSO https://repo.maven.apache.org/maven2/org/scala-lang/scala3-interfaces/3.3.6/scala3-interfaces-3.3.6.jar
curl --retry 2 -fsSO https://repo.maven.apache.org/maven2/org/scala-lang/scala3-library_3/3.3.6/scala3-library_3-3.3.6.jar
curl --retry 2 -fsSO https://repo.maven.apache.org/maven2/org/scala-lang/tasty-core_3/3.3.6/tasty-core_3-3.3.6.jar
curl --retry 2 -fsSO https://repo.maven.apache.org/maven2/org/scala-lang/modules/scala-asm/9.8.0-scala-1/scala-asm-9.8.0-scala-1.jar
curl --retry 2 -fsSO https://repo.maven.apache.org/maven2/org/scala-lang/scala-library/2.13.16/scala-library-2.13.16.jar
curl --retry 2 -fsSO https://repo.maven.apache.org/maven2/org/scala-sbt/compiler-interface/1.10.4/compiler-interface-1.10.4.jar
curl --retry 2 -fsSO https://repo.maven.apache.org/maven2/org/scala-sbt/util-interface/1.10.4/util-interface-1.10.4.jar
curl --retry 2 -fsSO https://repo.maven.apache.org/maven2/org/scala-lang/scala3-tasty-inspector_3/3.3.6/scala3-tasty-inspector_3-3.3.6.jar
sha256sum -c "$GITHUB_WORKSPACE/adapters/ml50/scala/packages.sha256"
