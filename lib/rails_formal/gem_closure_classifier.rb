# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  # Phase 3 (#20, #21, #191, #196):
  # Parses Gemfile and Gemfile.lock to compute the transitive dependency closure,
  # classifies every Gem (pure_ruby, ruby_c, ruby_cpp, ruby_rust, ffi,
  # external_shared_lib, binary_only, external_service), tracks reachability
  # from app/config Ruby sources, and explicitly flags dynamic-loading uncertainty.
  module GemClosureClassifier
    SCHEMA_VERSION = 1
    KIND = "rails_formal_gem_dependency_closure"

    CATEGORIES = %w[
      pure_ruby
      ruby_c
      ruby_cpp
      ruby_rust
      ffi
      external_shared_lib
      binary_only
      external_service
    ].freeze

    KNOWN_CLASSIFICATIONS = {
      "sqlite3" => ["ruby_c", ["libsqlite3"]],
      "pg" => ["external_shared_lib", ["libpq", "postgresql"]],
      "mysql2" => ["external_shared_lib", ["libmysqlclient", "mysql"]],
      "nokogiri" => ["ruby_c", ["libxml2", "libxslt"]],
      "json" => ["ruby_c", []],
      "bigdecimal" => ["ruby_c", []],
      "openssl" => ["external_shared_lib", ["libssl", "libcrypto"]],
      "puma" => ["ruby_c", []],
      "nio4r" => ["ruby_c", []],
      "msgpack" => ["ruby_c", []],
      "bootsnap" => ["ruby_c", []],
      "bcrypt" => ["ruby_c", []],
      "psych" => ["ruby_c", ["libyaml"]],
      "date" => ["ruby_c", []],
      "io-console" => ["ruby_c", []],
      "stringio" => ["ruby_c", []],
      "strscan" => ["ruby_c", []],
      "prism" => ["ruby_c", []],
      "racc" => ["ruby_c", []],
      "ffi" => ["ffi", ["libffi"]],
      "fiddle" => ["ffi", ["libffi"]],
      "sassc" => ["ruby_cpp", ["libsass"]],
      "rugged" => ["ruby_c", ["libgit2"]],
      "rb_sys" => ["ruby_rust", ["rustc"]],
      "oxidize" => ["ruby_rust", ["rustc"]],
      "wasmtime" => ["ruby_rust", ["rustc"]],
      "tiktoken_ruby" => ["ruby_rust", ["rustc"]],
      "redis" => ["external_service", ["redis-server"]],
      "redis-client" => ["external_service", ["redis-server"]],
      "sidekiq" => ["external_service", ["redis-server"]],
      "faraday" => ["external_service", ["http"]],
      "net-http" => ["external_service", ["http"]]
    }.freeze

    DYNAMIC_LOAD_RE = /\b(?:autoload|const_get|require_relative\s*\(|require\s+[^"']|Kernel\.require|ActiveSupport::Dependencies)\b/

    module_function

    def parse_gemfile_lock(lock_content)
      specs = {}
      direct_deps = []
      platforms = []
      section = nil
      current_spec = nil

      lock_content.each_line do |raw|
        line = raw.rstrip
        case line
        when /\AGEM\z/, /\APATH\z/, /\AGIT\z/
          section = :specs
          current_spec = nil
          next
        when /\APLATFORMS\z/
          section = :platforms
          current_spec = nil
          next
        when /\ADEPENDENCIES\z/
          section = :dependencies
          current_spec = nil
          next
        when /\A[A-Z ]+\z/
          section = :other
          current_spec = nil
          next
        end

        case section
        when :specs
          if (m = line.match(/\A    ([A-Za-z0-9_.\-]+)\s+\(([^)]+)\)\z/))
            name = m[1]
            ver_plat = m[2]
            parts = ver_plat.split("-", 2)
            version = parts[0]
            platform = parts[1] || "ruby"
            specs[name] ||= {
              "name" => name,
              "version" => version,
              "platforms" => [],
              "dependencies" => []
            }
            specs[name]["platforms"] |= [platform]
            current_spec = specs[name]
          elsif current_spec && (m = line.match(/\A      ([A-Za-z0-9_.\-]+)/))
            current_spec["dependencies"] |= [m[1]]
          end
        when :platforms
          trimmed = line.strip
          platforms << trimmed unless trimmed.empty?
        when :dependencies
          if (m = line.match(/\A  ([A-Za-z0-9_.\-]+)/))
            direct_deps |= [m[1]]
          end
        end
      end

      { "specs" => specs, "direct_dependencies" => direct_deps.sort, "platforms" => platforms.uniq.sort }
    end

    def classify_gem(name, spec)
      if KNOWN_CLASSIFICATIONS.key?(name)
        cat, native_deps = KNOWN_CLASSIFICATIONS.fetch(name)
        return [cat, native_deps]
      end

      plats = Array(spec["platforms"])
      has_binary_plat = plats.any? { |p| p != "ruby" && p.match?(/linux|darwin|mingw|mswin|arm64|x86_64|x64/) }
      return ["binary_only", ["precompiled_native_gem"]] if has_binary_plat

      ["pure_ruby", []]
    end

    def scan_dynamic_loading(app_root)
      sites = []
      %w[app config lib].each do |sub|
        dir = File.join(app_root, sub)
        next unless Dir.exist?(dir)

        Dir.glob(File.join(dir, "**", "*.rb")).sort.each do |file|
          rel = file.sub("#{File.expand_path(app_root)}/", "")
          File.read(file, encoding: "utf-8").each_line.with_index(1) do |line, ln|
            next unless line.match?(DYNAMIC_LOAD_RE)

            sites << { "file" => rel, "line" => ln, "snippet" => line.strip[0, 120] }
          end
        end
      end
      sites
    end

    def analyze(app_root:)
      root = File.expand_path(app_root)
      lock_path = File.join(root, "Gemfile.lock")
      raise ArgumentError, "Gemfile.lock not found at #{lock_path}" unless File.file?(lock_path)

      lock_content = File.read(lock_path, encoding: "utf-8")
      parsed = parse_gemfile_lock(lock_content)
      specs = parsed["specs"]
      direct = parsed["direct_dependencies"]

      # Transitive closure from direct dependencies
      reachable = {}
      queue = direct.dup
      direct.each { |d| reachable[d] = "direct" }
      until queue.empty?
        cur = queue.shift
        spec = specs[cur]
        next unless spec

        spec["dependencies"].each do |dep|
          next if reachable.key?(dep)

          reachable[dep] = "transitive"
          queue << dep
        end
      end

      dynamic_sites = scan_dynamic_loading(root)
      reachability_uncertain = !dynamic_sites.empty?

      gems = specs.keys.sort.map do |name|
        spec = specs[name]
        category, native_deps = classify_gem(name, spec)
        reach = reachable[name] || (reachability_uncertain ? "dynamic_uncertain" : "unreachable_in_lock")
        is_native = %w[ruby_c ruby_cpp ruby_rust ffi external_shared_lib binary_only].include?(category)

        {
          "name" => name,
          "version" => spec["version"],
          "platforms" => spec["platforms"],
          "dependencies" => spec["dependencies"].sort,
          "category" => category,
          "native_dependencies" => native_deps,
          "reachability" => reach,
          "analysis_status" => is_native ? "contract_required" : "ruby_source_analyzable",
          "proof_status" => is_native ? "blocked" : "not_run",
          "assumptions" => is_native ? ["Native/external implementation lies in explicit TCB unless verified with checked certificate"] : ["Pure Ruby semantics subject to Phase 1 coverage"],
          "unsupported_notes" => is_native ? ["C/C++/Rust/FFI internals not verified in Lean kernel"] : []
        }
      end

      category_tally = CATEGORIES.to_h { |c| [c, gems.count { |g| g["category"] == c }] }

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "app_root" => root,
        "gemfile_lock_sha256" => Digest::SHA256.hexdigest(lock_content),
        "platforms" => parsed["platforms"],
        "direct_dependency_count" => direct.length,
        "total_gem_count" => gems.length,
        "category_tally" => category_tally,
        "dynamic_loading_uncertain" => reachability_uncertain,
        "dynamic_loading_sites_count" => dynamic_sites.length,
        "dynamic_loading_sites" => dynamic_sites.first(25),
        "gems" => gems
      }
    end
  end
end
