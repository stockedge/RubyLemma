# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "json-schema"
require "open3"
require "time"
require "tmpdir"
require_relative "../ml50/canonical"

JSON::Validator.use_multi_json = false

module RailsFormal
  # ML50 is the language-independent catalog and evidence gate for the TIOBE
  # Top 50 work stream (#85). The module deliberately keeps three things
  # separate:
  #
  #   * the fixed language snapshot and its month/substitution rules (#86),
  #   * capability claims, which are accepted only when a checked evidence
  #     record and an available toolchain back them, and
  #   * native toolchain/quickstart observations, which never promote a
  #     translation or proof capability by themselves.
  #
  # Everything fails closed. A missing observation, a missing toolchain, or an
  # unsupported evidence kind yields a non-success cell; it is never counted as
  # a pass.
  module ML50
    class InvalidCatalog < StandardError; end

    ROOT = File.expand_path("../..", __dir__)
    CATALOG_ROOT = File.join(ROOT, "rails_formal/ml50")
    SNAPSHOT_PATH = File.join(CATALOG_ROOT, "snapshot.json")
    CAPABILITIES_PATH = File.join(CATALOG_ROOT, "capabilities.json")
    OBSERVATIONS_PATH = File.join(CATALOG_ROOT, "toolchain_observations.json")
    MATRIX_PATH = File.join(CATALOG_ROOT, "capability_matrix.json")
    DASHBOARD_PATH = File.join(CATALOG_ROOT, "CAPABILITY_DASHBOARD.md")
    DECEMBER_OBSERVATION_PATH = File.join(CATALOG_ROOT, "observations/tiobe-2026-12.json")
    SCHEMA_ROOT = File.join(CATALOG_ROOT, "schemas")

    DIRECTIONS = %w[source_to_model model_to_source].freeze
    SUCCESS_KINDS = %w[parsed typed executed proved translated].freeze
    NON_SUCCESS_KINDS = %w[unknown unsupported blocked].freeze
    EVIDENCE_KINDS = (SUCCESS_KINDS + NON_SUCCESS_KINDS).freeze
    OBSERVATION_STATUSES = %w[available version_mismatch blocked].freeze
    QUICKSTART_STATUSES = %w[passed failed blocked not_configured].freeze

    LANGUAGE_COUNT = 50
    FIRST_ISSUE = 110
    LAST_ISSUE = 159
    MONTH_PATTERN = /\A\d{4}-(0[1-9]|1[0-2])\z/
    SHA256_PATTERN = /\A[0-9a-f]{64}\z/
    ML50_ID_PATTERN = /\AML50-L\d{2}\z/
    DATE_TIME_PATTERN = /\A\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z\z/

    module_function

    # Review pins live outside the candidate JSON. The August registration
    # remains provisional. Updating the observed ranking never changes it.
    def registered_target_digest
      "acc384a33b6d7c33171de29a9210cf6bf392482a70e0484000259a06390a6511"
    end

    DECEMBER_CAPTURE_DIGEST = "bfc1f31c50f34c6d47042af36ec3f299d990581391d3b150fd32f521de4eb212"

    def load_json(path)
      JSON.parse(File.read(path, encoding: "utf-8"))
    rescue Errno::ENOENT
      raise InvalidCatalog, "missing ML50 file: #{path}"
    rescue JSON::ParserError => error
      raise InvalidCatalog, "invalid JSON in #{path}: #{error.message}"
    end

    def write_json(path, document)
      FileUtils.mkdir_p(File.dirname(path))
      File.write(path, JSON.pretty_generate(document) + "\n", encoding: "utf-8")
    end

    def sha256(bytes)
      Digest::SHA256.hexdigest(bytes)
    end

    def file_sha256(path)
      sha256(File.binread(path))
    end

    # Metadata files are checked out with CRLF on Windows and LF elsewhere.
    # Hash their canonical LF form so the generated matrix is platform-stable.
    def text_sha256(path)
      sha256(File.binread(path).gsub("\r\n", "\n"))
    end

    def schema_path(name)
      path = File.join(SCHEMA_ROOT, "#{name}.schema.json")
      raise InvalidCatalog, "unknown ML50 schema #{name.inspect}" unless File.file?(path)

      path
    end

    def validate_schema!(name, document)
      schema = JSON.parse(File.read(schema_path(name), encoding: "utf-8"))
      errors = JSON::Validator.fully_validate(schema, document, version: :draft6)
      return document if errors.empty?

      raise InvalidCatalog, "JSON Schema #{name} validation failed: #{errors.first(10).join('; ')}"
    rescue JSON::Schema::SchemaError => error
      raise InvalidCatalog, "invalid checked-in ML50 schema #{name}: #{error.message}"
    end

    def load_snapshot(root: ROOT)
      path = root == ROOT ? SNAPSHOT_PATH : File.join(root, "rails_formal/ml50/snapshot.json")
      load_json(path)
    end

    def load_capabilities(root: ROOT)
      path = root == ROOT ? CAPABILITIES_PATH : File.join(root, "rails_formal/ml50/capabilities.json")
      load_json(path)
    end

    def load_observations(root: ROOT)
      path = root == ROOT ? OBSERVATIONS_PATH : File.join(root, "rails_formal/ml50/toolchain_observations.json")
      load_json(path)
    end

    def load_december_observation(root: ROOT)
      path = root == ROOT ? DECEMBER_OBSERVATION_PATH : File.join(root, "rails_formal/ml50/observations/tiobe-2026-12.json")
      load_json(path)
    end

    def validate!(root: ROOT, require_generated: false)
      snapshot = load_snapshot(root: root)
      capabilities = load_capabilities(root: root)
      observations = load_observations(root: root)
      december = load_december_observation(root: root)

      matrix = capability_matrix(capabilities, snapshot: snapshot, observations: observations, root: root)
      validate_december_observation!(december, snapshot: snapshot)
      if require_generated
        diff = load_json(File.join(root, "rails_formal/ml50/observations/target-diff-2026-12.json"))
        raise InvalidCatalog, "December target diff is stale" unless diff.eql?(target_diff(root: root))

        checked_in = load_json(File.join(root, "rails_formal/ml50/capability_matrix.json"))
        unless checked_in == matrix
          raise InvalidCatalog,
                "capability_matrix.json is stale; regenerate with `ruby tools/ml50.rb matrix --write`"
        end

        dashboard = render_dashboard(snapshot: snapshot, capabilities: capabilities,
                                     observations: observations, matrix: matrix, december: december)
        dashboard_path = File.join(root, "rails_formal/ml50/CAPABILITY_DASHBOARD.md")
        unless File.file?(dashboard_path) && File.read(dashboard_path, encoding: "utf-8") == dashboard
          raise InvalidCatalog,
                "CAPABILITY_DASHBOARD.md is stale; regenerate with `ruby tools/ml50.rb dashboard --write`"
        end
      end

      {
        "snapshot" => snapshot,
        "capabilities" => capabilities,
        "observations" => observations,
        "december" => december,
        "matrix" => matrix
      }
    end

    # ---- snapshot validation -------------------------------------------------

    def validate_snapshot!(snapshot, root: ROOT)
      validate_schema!("snapshot", snapshot)

      source = snapshot.fetch("source")
      observed_month = source.fetch("observed_month")
      target_month = snapshot.fetch("target_month")
      raise InvalidCatalog, "source observed_month is malformed" unless observed_month.match?(MONTH_PATTERN)
      raise InvalidCatalog, "target_month is malformed" unless target_month.match?(MONTH_PATTERN)
      raise InvalidCatalog, "source captured_at must be RFC3339 UTC" unless source.fetch("captured_at").match?(DATE_TIME_PATTERN)

      languages = snapshot.fetch("languages")
      raise InvalidCatalog, "snapshot must contain exactly #{LANGUAGE_COUNT} languages, got #{languages.length}" unless
        languages.length == LANGUAGE_COUNT

      ranks = languages.map { |language| language.fetch("tiobe_rank") }
      expected_ranks = (1..LANGUAGE_COUNT).to_a
      raise InvalidCatalog, "TIOBE ranks must be exactly 1..#{LANGUAGE_COUNT} without gaps" unless ranks.sort == expected_ranks

      ids = languages.map { |language| language.fetch("ml50_id") }
      raise InvalidCatalog, "ML50 IDs must be unique" unless ids.uniq.length == ids.length
      expected_ids = (1..LANGUAGE_COUNT).map { |index| format("ML50-L%02d", index) }
      raise InvalidCatalog, "ML50 IDs must cover ML50-L01..ML50-L50" unless ids.sort == expected_ids.sort
      issues = languages.map { |language| language.fetch("issue") }
      raise InvalidCatalog, "language issue IDs must be unique" unless issues.uniq.length == issues.length
      raise InvalidCatalog, "language issue IDs must cover #{FIRST_ISSUE}..#{LAST_ISSUE}" unless
        issues.sort == (FIRST_ISSUE..LAST_ISSUE).to_a
      names = languages.map { |language| language.fetch("tiobe_name").downcase }
      raise InvalidCatalog, "TIOBE language names must be unique" unless names.uniq.length == names.length

      languages.each do |language|
        rank = language.fetch("tiobe_rank")
        raise InvalidCatalog, "rank #{rank} snapshot month differs from source observed_month" unless
          language.fetch("snapshot_month") == observed_month
        raise InvalidCatalog, "rank #{rank} captured_at differs from the snapshot capture time" unless
          language.fetch("captured_at") == source.fetch("captured_at")
        raise InvalidCatalog, "rank #{rank} has an empty dialect" if language.fetch("dialect").strip.empty?
        raise InvalidCatalog, "rank #{rank} has an empty version" if language.fetch("version").strip.empty?
        raise InvalidCatalog, "rank #{rank} has no source URL" if language.fetch("source_url").strip.empty?
        validate_toolchain!(language.fetch("toolchain"), language: language)
      end

      toolchain_names = languages.map { |language| language.dig("toolchain", "name").downcase }
      raise InvalidCatalog, "toolchain names must identify a single language" unless toolchain_names.uniq.length == toolchain_names.length

      validate_confirmation!(snapshot, observed_month: observed_month, target_month: target_month)
      validate_baseline_and_substitutions!(snapshot)
      unless ::ML50::Canonical.sha256(snapshot) == registered_target_digest
        raise InvalidCatalog, "unregistered target: changing the snapshot requires independent review"
      end
      validate_december_observation_files!(snapshot, root: root)
      snapshot
    end

    def validate_toolchain!(toolchain, language:)
      raise InvalidCatalog, "rank #{language.fetch('tiobe_rank')} toolchain has an empty name" if
        toolchain.fetch("name").strip.empty?
      raise InvalidCatalog, "rank #{language.fetch('tiobe_rank')} toolchain has an empty target version" if
        toolchain.fetch("target_version").strip.empty?
      probes = toolchain.fetch("probes")
      raise InvalidCatalog, "rank #{language.fetch('tiobe_rank')} toolchain probes must be arrays" unless
        probes.is_a?(Array) && probes.all? { |probe| probe.is_a?(Array) && probe.all? { |arg| arg.is_a?(String) } }
      if toolchain["minimum_version"] && !toolchain["minimum_version"].match?(/\A\d+(?:\.\d+){0,3}\z/)
        raise InvalidCatalog, "rank #{language.fetch('tiobe_rank')} minimum_version is malformed"
      end
      quickstart = toolchain["quickstart"]
      return if quickstart.nil?

      raise InvalidCatalog, "rank #{language.fetch('tiobe_rank')} quickstart source is missing" if
        quickstart.fetch("source").to_s.empty?
      steps = quickstart.fetch("steps")
      raise InvalidCatalog, "rank #{language.fetch('tiobe_rank')} quickstart steps must be nonempty arrays" unless
        steps.is_a?(Array) && !steps.empty? &&
        steps.all? { |step| step.fetch("command").is_a?(Array) && step.fetch("command").all? { |arg| arg.is_a?(String) } }
      raise InvalidCatalog, "rank #{language.fetch('tiobe_rank')} quickstart expected_stdout is missing" if
        quickstart.fetch("expected_stdout").to_s.empty?
      negative = quickstart["negative_control"]
      return if negative.nil?

      raise InvalidCatalog, "rank #{language.fetch('tiobe_rank')} negative control must not expect the success output" if
        negative.fetch("expected_stdout") == quickstart.fetch("expected_stdout")
    end

    def validate_confirmation!(snapshot, observed_month:, target_month:)
      confirmation = snapshot.fetch("target_confirmation")
      raise InvalidCatalog, "confirmation required_month must equal target_month" unless
        confirmation.fetch("required_month") == target_month
      status = snapshot.fetch("status")

      if observed_month != target_month
        raise InvalidCatalog, "a snapshot whose observed month differs from the target month must be provisional" unless
          status == "provisional"
        raise InvalidCatalog, "a provisional snapshot cannot be confirmed" if confirmation.fetch("confirmed")
        raise InvalidCatalog, "provisional snapshot must explain why it is provisional" if
          snapshot.fetch("status_reason").to_s.strip.empty?
      end

      if confirmation.fetch("confirmed")
        raise InvalidCatalog, "confirmed snapshot must match the target month" unless observed_month == target_month
        raise InvalidCatalog, "confirmed snapshot must be marked confirmed" unless status == "confirmed"
        raise InvalidCatalog, "confirmed snapshot must name its approval issue" unless
          confirmation["approval_issue"].is_a?(Integer)
        raise InvalidCatalog, "confirmed snapshot must record confirmed_at" unless
          confirmation["confirmed_at"].to_s.match?(DATE_TIME_PATTERN)
      end

      return unless snapshot["status"] == "confirmed" && !confirmation.fetch("confirmed")

      raise InvalidCatalog, "a confirmed snapshot needs confirmation.confirmed = true"
    end

    def baseline_names(snapshot)
      snapshot.fetch("baseline_2026_08").fetch("languages_by_rank")
    end

    def validate_baseline_and_substitutions!(snapshot)
      baseline = snapshot.fetch("baseline_2026_08")
      names = baseline.fetch("languages_by_rank")
      raise InvalidCatalog, "baseline must contain exactly #{LANGUAGE_COUNT} names" unless names.length == LANGUAGE_COUNT
      raise InvalidCatalog, "baseline names must be unique" unless names.map(&:downcase).uniq.length == LANGUAGE_COUNT
      raise InvalidCatalog, "baseline month must match source observed month" unless
        baseline.fetch("month") == "2026-08"

      substitutions = snapshot.fetch("substitutions")
      by_rank = substitutions.group_by { |substitution| substitution.fetch("rank") }
      substitutions.each do |substitution|
        rank = substitution.fetch("rank")
        expected = names.fetch(rank - 1)
        raise InvalidCatalog, "substitution rank #{rank} has the wrong baseline origin" unless
          substitution.fetch("from") == expected
        approval = substitution.fetch("approval")
        raise InvalidCatalog, "substitution at rank #{rank} is not approved" unless approval.fetch("status") == "approved"
        raise InvalidCatalog, "substitution at rank #{rank} needs a nonempty reason" if
          substitution.fetch("reason").to_s.strip.empty?
        raise InvalidCatalog, "substitution at rank #{rank} needs an approval issue" unless
          approval["issue"].is_a?(Integer)
        raise InvalidCatalog, "substitution at rank #{rank} needs an approver" if
          approval.fetch("approved_by").to_s.strip.empty?
        raise InvalidCatalog, "substitution at rank #{rank} approval date is malformed" unless
          approval.fetch("approved_at").to_s.match?(/\A\d{4}-\d{2}-\d{2}\z/)
        raise InvalidCatalog, "substitution at rank #{rank} needs an approval URL" unless
          approval.fetch("url") == "https://github.com/stockedge/lean-ruby-transpiler/issues/#{approval['issue']}"
      end

      snapshot.fetch("languages").each do |language|
        rank = language.fetch("tiobe_rank")
        expected = names.fetch(rank - 1)
        next if language.fetch("tiobe_name") == expected

        substitution = by_rank.fetch(rank, []).find { |item| item.fetch("to") == language.fetch("tiobe_name") }
        raise InvalidCatalog, "unapproved language substitution at rank #{rank}: #{expected.inspect} -> " \
                              "#{language.fetch('tiobe_name').inspect}" unless substitution
      end

      substitutions.each do |substitution|
        language = snapshot.fetch("languages").find { |item| item.fetch("tiobe_rank") == substitution.fetch("rank") }
        raise InvalidCatalog, "substitution at rank #{substitution.fetch('rank')} does not match the snapshot row" unless
          language && language.fetch("tiobe_name") == substitution.fetch("to")
      end
    end

    def validate_december_observation_files!(snapshot, root: ROOT)
      target_month = snapshot.fetch("target_month")
      return unless target_month == "2026-12"

      confirmation = snapshot.fetch("target_confirmation")
      return if confirmation.fetch("confirmed")

      path = File.join(root, "rails_formal/ml50/observations/tiobe-2026-12.json")
      raise InvalidCatalog, "2026-12 target requires the captured December observation" unless File.file?(path)
    end

    # ---- capability claims and matrix ----------------------------------------

    def load_capability_document(root: ROOT)
      load_capabilities(root: root)
    end

    def validate_capabilities!(document, snapshot:, observations: nil, root: ROOT)
      validate_schema!("capabilities", document)
      languages = snapshot.fetch("languages").to_h { |language| [language.fetch("ml50_id"), language] }
      features = document.fetch("features").to_h { |feature| [feature.fetch("id"), feature] }
      raise InvalidCatalog, "ML50 capability feature IDs must be unique" unless features.length == document.fetch("features").length

      evidence_by_id = {}
      document.fetch("evidence").each do |evidence|
        validate_evidence!(evidence, languages: languages, features: features, root: root,
                                     observations: observations)
        existing = evidence_by_id[evidence.fetch("id")]
        raise InvalidCatalog, "duplicate ML50 evidence ID #{evidence.fetch('id')}" if existing
        evidence_by_id[evidence.fetch("id")] = evidence
      end

      claim_keys = {}
      document.fetch("claims").each do |claim|
        validate_claim!(claim, languages: languages, features: features)
        key = [claim.fetch("language_id"), claim.fetch("direction"), claim.fetch("feature")]
        raise InvalidCatalog, "duplicate ML50 capability claim for #{key.join('/')}" if claim_keys[key]
        claim_keys[key] = true

        evidence = evidence_by_id[claim.fetch("evidence_id")]
        raise InvalidCatalog, "capability claim #{key.join('/')} references missing evidence" unless evidence
        unless [claim["language_id"], claim["direction"], claim["feature"], claim["kind"]] ==
               [evidence["language_id"], evidence["direction"], evidence["feature"], evidence["kind"]]
          raise InvalidCatalog, "capability claim #{key.join('/')} does not match its evidence record"
        end
        raise InvalidCatalog, "capability claim #{key.join('/')} is not backed by passed evidence" unless
          evidence.fetch("status") == "passed"
        conflict = evidence_by_id.values.find do |other|
          other.values_at("language_id", "direction", "feature") == key &&
            other["commit"] == evidence["commit"] && other["status"] != "passed"
        end
        if conflict
          raise InvalidCatalog, "capability claim #{key.join('/')} conflicts with #{conflict['id']}"
        end
      end

      document
    end

    def validate_evidence!(evidence, languages:, features:, root:, observations:)
      language = languages[evidence.fetch("language_id")]
      raise InvalidCatalog, "evidence #{evidence.fetch('id')} references an unknown language" unless language
      feature = features[evidence.fetch("feature")]
      raise InvalidCatalog, "evidence #{evidence.fetch('id')} references an unknown feature" unless feature
      direction = evidence.fetch("direction")
      raise InvalidCatalog, "evidence #{evidence.fetch('id')} has an unknown direction" unless
        DIRECTIONS.include?(direction) && feature.fetch("directions").include?(direction)
      kind = evidence.fetch("kind")
      raise InvalidCatalog, "evidence #{evidence.fetch('id')} has an unknown evidence kind" unless
        EVIDENCE_KINDS.include?(kind)
      status = evidence.fetch("status")
      raise InvalidCatalog, "evidence #{evidence.fetch('id')} has an unknown status" unless
        %w[passed failed unknown unsupported blocked].include?(status)
      raise InvalidCatalog, "non-success evidence #{evidence.fetch('id')} cannot be passed" if
        NON_SUCCESS_KINDS.include?(kind) && status == "passed"
      raise InvalidCatalog, "evidence #{evidence.fetch('id')} must be repository-relative" if
        evidence.fetch("artifact").fetch("path").start_with?("/") ||
        evidence.fetch("artifact").fetch("path").split("/").include?("..")
      artifact_path = File.join(root, evidence.fetch("artifact").fetch("path"))
      raise InvalidCatalog, "evidence #{evidence.fetch('id')} artifact is missing" unless File.file?(artifact_path)
      unless file_sha256(artifact_path) == evidence.fetch("artifact").fetch("sha256")
        raise InvalidCatalog, "evidence #{evidence.fetch('id')} artifact digest is stale"
      end
      raise InvalidCatalog, "evidence #{evidence.fetch('id')} command must be an array" unless
        evidence.fetch("command").is_a?(Array) && evidence.fetch("command").all? { |arg| arg.is_a?(String) }
      raise InvalidCatalog, "evidence #{evidence.fetch('id')} must record the tool version" if
        evidence.fetch("tool_version").to_s.strip.empty?
      raise InvalidCatalog, "evidence #{evidence.fetch('id')} commit is malformed" unless
        evidence.fetch("commit").match?(/\A[0-9a-f]{7,40}\z/)
      raise InvalidCatalog, "evidence #{evidence.fetch('id')} captured_at is malformed" unless
        evidence.fetch("captured_at").match?(DATE_TIME_PATTERN)
      raise InvalidCatalog, "evidence #{evidence.fetch('id')} has no boundary statement" if
        evidence.fetch("boundary").to_s.strip.empty?

      if SUCCESS_KINDS.include?(kind) && status == "passed"
        observation = observations && Array(observations["languages"]).find do |item|
          item.fetch("ml50_id") == evidence.fetch("language_id")
        end
        unless observation && observation.fetch("status") == "available" &&
               observation.fetch("compatible") == true
          raise InvalidCatalog, "evidence #{evidence.fetch('id')} is blocked: toolchain is not observed as available"
        end
        if observation.fetch("toolchain") != language.dig("toolchain", "name")
          raise InvalidCatalog, "evidence #{evidence.fetch('id')} toolchain observation does not match the snapshot"
        end
        if evidence["tool"] == observation["toolchain"] && evidence["tool_version"] != observation["observed_version"]
          raise InvalidCatalog, "evidence #{evidence.fetch('id')} version differs from the observed toolchain"
        end
      end

      if kind == "proved"
        proof = evidence.fetch("proof")
        %w[theorem module].each do |key|
          raise InvalidCatalog, "proof evidence #{evidence.fetch('id')} is missing #{key}" if
            proof.fetch(key).to_s.strip.empty?
        end
        raise InvalidCatalog, "proof evidence #{evidence.fetch('id')} must be kernel checked" unless
          proof.fetch("kernel_checked") == true
        raise InvalidCatalog, "proof evidence #{evidence.fetch('id')} must be sorry-free" unless
          proof.fetch("sorry_free") == true
        raise InvalidCatalog, "proof evidence #{evidence.fetch('id')} must list its axioms" unless
          proof.fetch("axioms").is_a?(Array)
      end
      evidence
    end

    def validate_claim!(claim, languages:, features:)
      language = languages[claim.fetch("language_id")]
      raise InvalidCatalog, "capability claim references an unknown language" unless language
      feature = features[claim.fetch("feature")]
      raise InvalidCatalog, "capability claim references an unknown feature" unless feature
      raise InvalidCatalog, "capability claim has an unknown direction" unless
        DIRECTIONS.include?(claim.fetch("direction")) && feature.fetch("directions").include?(claim.fetch("direction"))
      kind = claim.fetch("kind")
      raise InvalidCatalog, "capability claim has an unknown evidence kind" unless EVIDENCE_KINDS.include?(kind)
      raise InvalidCatalog, "non-success evidence kind #{kind} cannot support a capability claim" unless
        SUCCESS_KINDS.include?(kind)
      raise InvalidCatalog, "capability claim must be passed" unless claim.fetch("status") == "passed"
      claim
    end

    def capability_matrix(document, snapshot:, observations:, root: ROOT)
      validate_snapshot!(snapshot, root: root)
      validate_observations!(observations, snapshot: snapshot, root: root)
      validate_capabilities!(document, snapshot: snapshot, observations: observations, root: root)
      languages = snapshot.fetch("languages")
      features = document.fetch("features")
      claims = document.fetch("claims").to_h do |claim|
        [[claim.fetch("language_id"), claim.fetch("direction"), claim.fetch("feature")], claim]
      end
      observation_by_language = Array(observations["languages"]).to_h do |item|
        [item.fetch("ml50_id"), item]
      end

      rows = languages.sort_by { |language| language.fetch("tiobe_rank") }.map do |language|
        observation = observation_by_language[language.fetch("ml50_id")]
        toolchain = {
          "name" => language.dig("toolchain", "name"),
          "target_version" => language.dig("toolchain", "version") || language.dig("toolchain", "target_version"),
          "observation_status" => observation ? observation.fetch("status") : "unknown",
          "observed_version" => observation && observation["observed_version"],
          "compatible" => observation ? observation.fetch("compatible") : false,
          "quickstart" => observation ? observation.dig("quickstart", "status") : "unknown"
        }
        cells = features.flat_map do |feature|
          feature.fetch("directions").map do |direction|
            claim = claims[[language.fetch("ml50_id"), direction, feature.fetch("id")]]
            if claim
              {
                "direction" => direction,
                "feature" => feature.fetch("id"),
                "evidence_kind" => claim.fetch("kind"),
                "status" => claim.fetch("status"),
                "success" => true,
                "evidence_ids" => [claim.fetch("evidence_id")],
                "reason" => claim["reason"]
              }
            else
              {
                "direction" => direction,
                "feature" => feature.fetch("id"),
                "evidence_kind" => "blocked",
                "status" => "blocked",
                "success" => false,
                "evidence_ids" => [],
                "reason" => "No ML50 capability evidence is recorded; language issue ##{language.fetch('issue')} remains open."
              }
            end
          end
        end
        {
          "ml50_id" => language.fetch("ml50_id"),
          "tiobe_rank" => language.fetch("tiobe_rank"),
          "tiobe_name" => language.fetch("tiobe_name"),
          "issue" => language.fetch("issue"),
          "toolchain" => toolchain,
          "capabilities" => cells
        }
      end

      cells = rows.flat_map { |row| row.fetch("capabilities") }
      counts = EVIDENCE_KINDS.to_h { |kind| [kind, cells.count { |cell| cell.fetch("evidence_kind") == kind }] }
      toolchain_counts = OBSERVATION_STATUSES.to_h do |status|
        [status, rows.count { |row| row.dig("toolchain", "observation_status") == status }]
      end
      quickstart_counts = (QUICKSTART_STATUSES + ["unknown"]).to_h do |status|
        [status, rows.count { |row| row.dig("toolchain", "quickstart") == status }]
      end

      {
        "schema_version" => 1,
        "generated_from" => {
          "snapshot" => "rails_formal/ml50/snapshot.json",
          "snapshot_sha256" => text_sha256(File.join(root, "rails_formal/ml50/snapshot.json")),
          "capabilities" => "rails_formal/ml50/capabilities.json",
          "capabilities_sha256" => text_sha256(File.join(root, "rails_formal/ml50/capabilities.json")),
          "toolchain_observations" => "rails_formal/ml50/toolchain_observations.json",
          "toolchain_observations_sha256" => text_sha256(File.join(root, "rails_formal/ml50/toolchain_observations.json"))
        },
        "summary" => {
          "languages" => rows.length,
          "capability_cells" => cells.length,
          "success_cells" => cells.count { |cell| cell.fetch("success") },
          "non_success_cells" => cells.count { |cell| !cell.fetch("success") },
          "by_kind" => counts,
          "toolchains" => toolchain_counts,
          "quickstarts" => quickstart_counts,
          "unsupported_or_unknown_counted_as_success" => false
        },
        "languages" => rows
      }
    end

    # ---- toolchain observations and quickstarts -----------------------------

    def validate_observations!(document, snapshot:, root: ROOT)
      validate_schema!("toolchain-observations", document)
      languages = snapshot.fetch("languages").to_h { |language| [language.fetch("ml50_id"), language] }
      entries = document.fetch("languages")
      raise InvalidCatalog, "toolchain observations must contain exactly #{LANGUAGE_COUNT} entries" unless
        entries.length == LANGUAGE_COUNT
      ids = entries.map { |entry| entry.fetch("ml50_id") }
      raise InvalidCatalog, "toolchain observations must have unique language IDs" unless ids.uniq.length == ids.length
      raise InvalidCatalog, "toolchain observations must cover every snapshot language" unless ids.sort == languages.keys.sort

      entries.each do |entry|
        language = languages.fetch(entry.fetch("ml50_id"))
        raise InvalidCatalog, "toolchain observation name does not match the snapshot for #{entry.fetch('ml50_id')}" unless
          entry.fetch("toolchain") == language.dig("toolchain", "name")
        status = entry.fetch("status")
        raise InvalidCatalog, "unknown toolchain status #{status.inspect}" unless OBSERVATION_STATUSES.include?(status)
        if status == "available"
          probe = entry.fetch("probe")
          raise InvalidCatalog, "#{entry.fetch('ml50_id')} available toolchain needs a successful probe" unless
            probe.fetch("exit_code") == 0
          raise InvalidCatalog, "#{entry.fetch('ml50_id')} available toolchain needs an observed version" if
            entry.fetch("observed_version").to_s.strip.empty?
          declared = language.dig("toolchain", "probes")
          raise InvalidCatalog, "#{entry.fetch('ml50_id')} probe command is not declared by the snapshot" unless
            declared.include?(probe.fetch("command"))
          observed_version = extract_version("#{probe.fetch('stdout')}\n#{probe.fetch('stderr')}",
                                              language.fetch("toolchain"))
          unless observed_version == entry.fetch("observed_version")
            raise InvalidCatalog, "#{entry.fetch('ml50_id')} observed version does not match its probe output"
          end
          raise InvalidCatalog, "#{entry.fetch('ml50_id')} available toolchain must be compatible" unless
            entry.fetch("compatible") == true
        else
          raise InvalidCatalog, "#{entry.fetch('ml50_id')} non-available toolchain cannot claim compatibility" if
            entry.fetch("compatible") == true
          raise InvalidCatalog, "#{entry.fetch('ml50_id')} non-available toolchain needs a reason" if
            entry.fetch("reason").to_s.strip.empty?
        end

        quickstart = entry.fetch("quickstart")
        quickstart_status = quickstart.fetch("status")
        raise InvalidCatalog, "#{entry.fetch('ml50_id')} has an unknown quickstart status" unless
          QUICKSTART_STATUSES.include?(quickstart_status)
        if quickstart_status == "passed"
          raise InvalidCatalog, "#{entry.fetch('ml50_id')} cannot pass a quickstart without an available toolchain" unless
            status == "available"
          raise InvalidCatalog, "#{entry.fetch('ml50_id')} passed quickstart needs a zero exit code" unless
            quickstart.fetch("exit_code") == 0
          spec = language.dig("toolchain", "quickstart")
          raise InvalidCatalog, "#{entry.fetch('ml50_id')} has no declared quickstart" unless spec
          expected = spec.fetch("expected_stdout")
          raise InvalidCatalog, "#{entry.fetch('ml50_id')} quickstart output differs from its declaration" unless
            normalize_stdout(quickstart.fetch("stdout")) == normalize_stdout(expected)
          negative = spec["negative_control"]
          if negative
            control = quickstart.fetch("negative_control")
            raise InvalidCatalog, "#{entry.fetch('ml50_id')} negative control was not detected" unless
              control.fetch("status") == "detected"
          end
        end
      end
      document
    end

    def normalize_stdout(value)
      value.to_s.gsub("\r\n", "\n")
    end

    def toolchain_matrix(document, snapshot:)
      languages = snapshot.fetch("languages").to_h { |language| [language.fetch("ml50_id"), language] }
      Array(document["languages"]).sort_by { |entry| languages.fetch(entry.fetch("ml50_id")).fetch("tiobe_rank") }.map do |entry|
        language = languages.fetch(entry.fetch("ml50_id"))
        {
          "ml50_id" => entry.fetch("ml50_id"),
          "tiobe_rank" => language.fetch("tiobe_rank"),
          "tiobe_name" => language.fetch("tiobe_name"),
          "issue" => language.fetch("issue"),
          "toolchain" => entry.fetch("toolchain"),
          "status" => entry.fetch("status"),
          "observed_version" => entry["observed_version"],
          "target_version" => language.dig("toolchain", "version") || language.dig("toolchain", "target_version"),
          "reason" => entry["reason"],
          "quickstart" => entry.dig("quickstart", "status")
        }
      end
    end

    def probe_toolchains(snapshot, root: ROOT, now: Time.now.utc, run_quickstarts: true)
      entries = snapshot.fetch("languages").sort_by { |language| language.fetch("tiobe_rank") }.map do |language|
        probe_language(language, root: root, now: now, run_quickstarts: run_quickstarts)
      end
      {
        "schema_version" => 1,
        "captured_at" => now.utc.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "host" => {
          "platform" => RUBY_PLATFORM,
          "ruby_version" => RUBY_VERSION,
          "note" => "Observed on the machine that generated this file; absence is reported as blocked, never as a pass."
        },
        "languages" => entries
      }
    end

    def probe_language(language, root:, now:, run_quickstarts:)
      spec = language.fetch("toolchain")
      result = nil
      spec.fetch("probes").each do |command|
        break if command.empty?

        result = execute(command, root: root)
        break if result.fetch("exit_code") == 0
      end

      base = {
        "ml50_id" => language.fetch("ml50_id"),
        "toolchain" => spec.fetch("name"),
        "target_version" => spec.fetch("target_version"),
        "probe" => result || {
          "command" => [],
          "exit_code" => nil,
          "stdout" => "",
          "stderr" => "",
          "stdout_sha256" => sha256(""),
          "stderr_sha256" => sha256("")
        },
        "observed_version" => nil,
        "compatible" => false,
        "reason" => nil,
        "status" => "blocked",
        "quickstart" => {
          "status" => "blocked",
          "reason" => "toolchain is not available",
          "exit_code" => nil,
          "stdout" => "",
          "expected_stdout" => spec.dig("quickstart", "expected_stdout").to_s,
          "negative_control" => { "status" => "blocked" }
        }
      }

      if result.nil? || result.fetch("exit_code") != 0
        base["reason"] = "no declared probe command executed successfully"
        return base
      end

      output = "#{result.fetch('stdout')}\n#{result.fetch('stderr')}"
      version = extract_version(output, spec)
      base["observed_version"] = version
      if version.nil?
        base["reason"] = "probe succeeded but no version matched #{spec.fetch('version_pattern').inspect}"
        return base
      end

      if spec["minimum_version"] && compare_versions(version, spec.fetch("minimum_version")) < 0
        base["status"] = "version_mismatch"
        base["reason"] = "observed #{version} is below the declared minimum #{spec.fetch('minimum_version')}"
        base["quickstart"]["reason"] = "toolchain version is below the declared minimum"
        return base
      end

      base["status"] = "available"
      base["compatible"] = true
      base["reason"] = "probe succeeded and the version satisfies the declared minimum"

      quickstart_spec = spec["quickstart"]
      if quickstart_spec.nil?
        base["quickstart"] = {
          "status" => "not_configured",
          "reason" => "no executable quickstart is checked in for this language",
          "exit_code" => nil,
          "stdout" => "",
          "expected_stdout" => "",
          "negative_control" => { "status" => "not_configured" }
        }
        return base
      end

      unless run_quickstarts
        base["quickstart"] = {
          "status" => "blocked",
          "reason" => "quickstart execution was disabled",
          "exit_code" => nil,
          "stdout" => "",
          "expected_stdout" => quickstart_spec.fetch("expected_stdout"),
          "negative_control" => { "status" => "blocked" }
        }
        return base
      end

      base["quickstart"] = run_quickstart(language, root: root)
      base["quickstart"].delete("steps")
      base
    end

    def extract_version(output, spec)
      pattern = Regexp.new(spec.fetch("version_pattern"))
      match = output.match(pattern)
      match && match[1]
    rescue RegexpError => error
      raise InvalidCatalog, "invalid version_pattern for #{spec.fetch('name')}: #{error.message}"
    end

    def compare_versions(left, right)
      left_parts = left.to_s.split(".").map(&:to_i)
      right_parts = right.to_s.split(".").map(&:to_i)
      length = [left_parts.length, right_parts.length].max
      (0...length).each do |index|
        comparison = left_parts.fetch(index, 0) <=> right_parts.fetch(index, 0)
        return comparison unless comparison.zero?
      end
      0
    end

    def execute(command, root:, chdir: root, timeout_seconds: 60)
      expanded = command.map { |arg| expand_placeholders(arg, root: root, tmp: nil) }
      stdout, stderr, status = Open3.capture3(*expanded, chdir: chdir)
      {
        "command" => command,
        "exit_code" => status.exitstatus,
        "stdout" => stdout,
        "stderr" => stderr,
        "stdout_sha256" => sha256(stdout),
        "stderr_sha256" => sha256(stderr)
      }
    rescue Errno::ENOENT => error
      {
        "command" => command,
        "exit_code" => nil,
        "stdout" => "",
        "stderr" => error.message,
        "stdout_sha256" => sha256(""),
        "stderr_sha256" => sha256(error.message)
      }
    rescue StandardError => error
      {
        "command" => command,
        "exit_code" => nil,
        "stdout" => "",
        "stderr" => "#{error.class}: #{error.message}",
        "stdout_sha256" => sha256(""),
        "stderr_sha256" => sha256("#{error.class}: #{error.message}")
      }
    end

    def run_quickstart(language, root:)
      spec = language.dig("toolchain", "quickstart")
      source = File.join(root, spec.fetch("source"))
      unless File.file?(source)
        return {
          "status" => "blocked",
          "reason" => "quickstart source is missing: #{spec.fetch('source')}",
          "exit_code" => nil,
          "stdout" => "",
          "expected_stdout" => spec.fetch("expected_stdout"),
          "negative_control" => { "status" => "blocked" }
        }
      end

      Dir.mktmpdir("ml50-quickstart-") do |tmp|
        run = execute_quickstart_steps(language, source: source, tmp: tmp, root: root)
        expected = spec.fetch("expected_stdout")
        unless run.fetch("status") == "passed"
          return run.merge("expected_stdout" => expected, "negative_control" => { "status" => "not_run" })
        end
        unless normalize_stdout(run.fetch("stdout")) == normalize_stdout(expected)
          return run.merge(
            "status" => "failed",
            "reason" => "quickstart stdout did not match the expected output",
            "expected_stdout" => expected,
            "negative_control" => { "status" => "not_run" }
          )
        end

        negative = spec["negative_control"]
        if negative.nil?
          return run.merge("expected_stdout" => expected, "negative_control" => { "status" => "not_configured" })
        end

        control_run = execute_quickstart_steps(language, source: source, tmp: tmp, root: root)
        detected = control_run.fetch("status") == "passed" &&
                   normalize_stdout(control_run.fetch("stdout")) != normalize_stdout(negative.fetch("expected_stdout"))
        run.merge(
          "expected_stdout" => expected,
          "negative_control" => {
            "status" => detected ? "detected" : "not_detected",
            "expected_stdout" => negative.fetch("expected_stdout"),
            "observed_stdout" => control_run.fetch("stdout"),
            "exit_code" => control_run.fetch("exit_code")
          }
        )
      end
    end

    def execute_quickstart_steps(language, source:, tmp:, root:)
      spec = language.dig("toolchain", "quickstart")
      transcript = []
      spec.fetch("steps").each do |step|
        command = step.fetch("command").map do |arg|
          expand_placeholders(arg, root: root, tmp: tmp, source: source)
        end
        stdout, stderr, status = Open3.capture3(*command, chdir: root)
        transcript << {
          "command" => step.fetch("command"),
          "exit_code" => status.exitstatus,
          "stdout" => stdout,
          "stderr" => stderr
        }
        next if status.success?

        return {
          "status" => "failed",
          "reason" => "quickstart step failed: #{step.fetch('command').join(' ')}",
          "exit_code" => status.exitstatus,
          "stdout" => transcript.map { |item| item.fetch("stdout") }.join,
          "stderr" => transcript.map { |item| item.fetch("stderr") }.join,
          "steps" => transcript
        }
      end

      {
        "status" => "passed",
        "reason" => nil,
        "exit_code" => transcript.last.fetch("exit_code"),
        "stdout" => transcript.last.fetch("stdout"),
        "stderr" => transcript.last.fetch("stderr"),
        "steps" => transcript
      }
    rescue Errno::ENOENT => error
      {
        "status" => "blocked",
        "reason" => "quickstart command is unavailable: #{error.message}",
        "exit_code" => nil,
        "stdout" => "",
        "stderr" => error.message,
        "steps" => transcript || []
      }
    end

    def expand_placeholders(value, root:, tmp:, source: nil)
      value
        .gsub("{root}", root)
        .gsub("{tmp}", tmp.to_s)
        .gsub("{source}", source.to_s)
        .gsub("{exe}", Gem.win_platform? ? ".exe" : "")
    end

    # ---- December observation ------------------------------------------------

    def validate_december_observation!(document, snapshot:)
      validate_schema!("tiobe-observation", document)
      month = document.fetch("observed_month")
      raise InvalidCatalog, "December observation month must be 2026-12" unless month == "2026-12"
      raise InvalidCatalog, "December observation must not be applied without approval" if
        document.fetch("applied") == true
      raise InvalidCatalog, "December observation must be unapproved until the Epic approves substitutions" unless
        document.fetch("status") == "unapproved"
      languages = document.fetch("languages")
      raise InvalidCatalog, "December observation must contain exactly 50 languages" unless languages.length == 50
      ranks = languages.map { |language| language.fetch("rank") }
      raise InvalidCatalog, "December observation ranks must be 1..50" unless ranks.sort == (1..50).to_a
      names = languages.map { |language| language.fetch("name").downcase }
      raise InvalidCatalog, "December observation languages must be unique" unless names.uniq.length == 50
      raise InvalidCatalog, "December observation raw HTML digest is malformed" unless
        document.fetch("raw_html_sha256").match?(SHA256_PATTERN)

      expected_dropped = snapshot.fetch("baseline_2026_08").fetch("languages_by_rank") - languages.map { |row| row.fetch("name") }
      expected_added = languages.map { |row| row.fetch("name") } - snapshot.fetch("baseline_2026_08").fetch("languages_by_rank")
      diff = document.fetch("diff_vs_provisional")
      raise InvalidCatalog, "December observation dropped list is stale" unless diff.fetch("dropped").sort == expected_dropped.sort
      raise InvalidCatalog, "December observation added list is stale" unless diff.fetch("added").sort == expected_added.sort
      unless ::ML50::Canonical.sha256(document) == DECEMBER_CAPTURE_DIGEST
        raise InvalidCatalog, "unregistered observation: December capture differs from the recorded source"
      end
      document
    end

    # Join by language rather than rank. A new occupant of the same rank
    # inherits neither a language identifier nor an issue or evidence.
    def target_diff(root: ROOT)
      snapshot = validate_snapshot!(load_snapshot(root: root), root: root)
      observed = validate_december_observation!(load_december_observation(root: root), snapshot: snapshot)
      baseline = snapshot.fetch("languages").to_h { |row| [row.fetch("tiobe_name"), row] }
      current = observed.fetch("languages").to_h { |row| [row.fetch("name"), row.fetch("rank")] }
      rows = (current.keys | baseline.keys).map do |name|
        previous = baseline[name]
        old_rank = previous && previous.fetch("tiobe_rank")
        new_rank = current[name]
        change = if !old_rank
          "added"
        elsif !new_rank
          "dropped"
        elsif old_rank == new_rank
          "unchanged"
        else
          "moved"
        end
        { "name" => name, "change" => change, "previous_rank" => old_rank, "observed_rank" => new_rank,
          "previous_id" => previous && previous.fetch("ml50_id"), "previous_issue" => previous && previous.fetch("issue") }
      end
      {
        "status" => "unapproved", "applied" => false, "source_url" => observed.fetch("source_url"),
        "baseline" => snapshot.fetch("snapshot_id"), "observation" => observed.fetch("snapshot_id"),
        "captured_at" => observed.fetch("captured_at"), "target_sha256" => ::ML50::Canonical.sha256(snapshot),
        "observation_sha256" => ::ML50::Canonical.sha256(observed),
        "counts" => rows.map { |row| row.fetch("change") }.tally, "languages" => rows
      }
    end

    # ---- dashboard -----------------------------------------------------------

    def render_dashboard(snapshot:, capabilities:, observations:, matrix:, december:)
      summary = matrix.fetch("summary")
      available = summary.dig("toolchains", "available")
      blocked = summary.dig("toolchains", "blocked")
      mismatch = summary.dig("toolchains", "version_mismatch")
      quickstarts = matrix.fetch("languages").group_by { |row| row.dig("toolchain", "quickstart") }
      passed_quickstarts = Array(quickstarts["passed"])
      blocked_quickstarts = matrix.fetch("languages").reject { |row| row.dig("toolchain", "quickstart") == "passed" }

      lines = []
      lines << "# ML50 capability dashboard"
      lines << ""
      lines << "Generated from `rails_formal/ml50/snapshot.json`, `capabilities.json`, and"
      lines << "`toolchain_observations.json` by `ruby tools/ml50.rb dashboard --write`."
      lines << "Do not edit this file by hand. Capability cells cannot be promoted without a"
      lines << "checked evidence record and an observed, compatible toolchain."
      lines << ""
      lines << "## Snapshot"
      lines << ""
      lines << "- Snapshot: `#{snapshot.fetch('snapshot_id')}`"
      lines << "- Target month: `#{snapshot.fetch('target_month')}`"
      lines << "- Observed month: `#{snapshot.fetch('source').fetch('observed_month')}`"
      lines << "- Status: **#{snapshot.fetch('status')}**"
      lines << "- Languages: **#{snapshot.fetch('languages').length}**"
      lines << "- Source: #{snapshot.fetch('source').fetch('url')}"
      lines << "- Captured at: `#{snapshot.fetch('source').fetch('captured_at')}`"
      lines << "- Provisional reason: #{snapshot.fetch('status_reason')}"
      lines << ""
      lines << "The live 2026-12 capture is kept separately in"
      lines << "`rails_formal/ml50/observations/tiobe-2026-12.json` with status"
      lines << "**#{december.fetch('status')}** and `applied: false`. It records"
      lines << "#{december.fetch('diff_vs_provisional').fetch('added').length} added and " \
               "#{december.fetch('diff_vs_provisional').fetch('dropped').length} dropped languages relative to"
      lines << "the provisional 2026-08 list. It cannot replace the snapshot until the Epic approves"
      lines << "the required issue additions."
      lines << ""
      lines << "## Capability matrix"
      lines << ""
      lines << "| Direction | Feature | Evidence kind | Cells | Counted as success |"
      lines << "| --- | --- | --- | ---: | ---: |"
      capabilities.fetch("features").each do |feature|
        feature.fetch("directions").each do |direction|
          cells = matrix.fetch("languages").flat_map { |row| row.fetch("capabilities") }
                          .select { |cell| cell.fetch("direction") == direction && cell.fetch("feature") == feature.fetch("id") }
          cells.group_by { |cell| cell.fetch("evidence_kind") }.sort.each do |kind, group|
            lines << "| `#{direction}` | `#{feature.fetch('id')}` | `#{kind}` | #{group.length} | " \
                     "#{group.count { |cell| cell.fetch('success') }} |"
          end
        end
      end
      lines << ""
      lines << "Totals: **#{summary.fetch('capability_cells')}** cells, **#{summary.fetch('success_cells')}**"
      lines << "successful, **#{summary.fetch('non_success_cells')}** blocked/unsupported/unknown."
      lines << "Unsupported and unknown cells are never counted as success."
      lines << ""
      lines << "## Toolchains"
      lines << ""
      lines << "- Available and compatible: **#{available}**"
      lines << "- Version mismatch (blocked): **#{mismatch}**"
      lines << "- Missing (blocked): **#{blocked}**"
      lines << "- Quickstarts passed: **#{Array(quickstarts['passed']).length}**"
      lines << "- Quickstarts not passed: **#{blocked_quickstarts.length}**"
      lines << ""
      lines << "### Real toolchains with a passing native quickstart"
      lines << ""
      if passed_quickstarts.empty?
        lines << "_None._"
      else
        lines << "| Rank | ML50 ID | Language | Issue | Toolchain | Observed version | Quickstart |"
        lines << "| ---: | --- | --- | ---: | --- | --- | --- |"
        passed_quickstarts.each do |row|
          lines << "| #{row.fetch('tiobe_rank')} | `#{row.fetch('ml50_id')}` | #{row.fetch('tiobe_name')} | " \
                   "##{row.fetch('issue')} | #{row.dig('toolchain', 'name')} | " \
                   "`#{row.dig('toolchain', 'observed_version')}` | `passed` |"
        end
      end
      lines << ""
      lines << "### Blocked or unverified toolchains"
      lines << ""
      lines << "| Rank | ML50 ID | Language | Issue | Toolchain | Status | Quickstart | Reason |"
      lines << "| ---: | --- | --- | ---: | --- | --- | --- | --- |"
      blocked_quickstarts.each do |row|
        reason = row.dig("toolchain", "observation_status") == "blocked" ? "probe failed or no executable was found" :
                 row.dig("toolchain", "observation_status") == "version_mismatch" ? "observed version is below the declared minimum" :
                 row.dig("toolchain", "quickstart") == "not_configured" ? "toolchain present but no executable quickstart is checked in" :
                 "quickstart did not pass"
        lines << "| #{row.fetch('tiobe_rank')} | `#{row.fetch('ml50_id')}` | #{row.fetch('tiobe_name')} | " \
                 "##{row.fetch('issue')} | #{row.dig('toolchain', 'name')} | " \
                 "`#{row.dig('toolchain', 'observation_status')}` | `#{row.dig('toolchain', 'quickstart')}` | #{reason} |"
      end
      lines << ""
      lines << "## Language list"
      lines << ""
      lines << "| Rank | ML50 ID | TIOBE language | Dialect | Version | Issue | Toolchain | Observed | Capability success |"
      lines << "| ---: | --- | --- | --- | --- | ---: | --- | --- | ---: |"
      matrix.fetch("languages").each do |row|
        success = row.fetch("capabilities").count { |cell| cell.fetch("success") }
        lines << "| #{row.fetch('tiobe_rank')} | `#{row.fetch('ml50_id')}` | #{row.fetch('tiobe_name')} | " \
                 "#{language_field(snapshot, row.fetch('ml50_id'), 'dialect')} | " \
                 "#{language_field(snapshot, row.fetch('ml50_id'), 'version')} | ##{row.fetch('issue')} | " \
                 "#{row.dig('toolchain', 'name')} | `#{row.dig('toolchain', 'observation_status')}` | #{success} |"
      end
      lines << ""
      lines << "## Gaps"
      lines << ""
      lines << "- The 2026-08 list is provisional; the 2026-12 live capture is unapproved and"
      lines << "  not applied. This is not a final TIOBE snapshot."
      lines << "- All capability cells are blocked until a language adapter and its evidence"
      lines << "  exist. Native quickstarts prove only toolchain availability, not translation"
      lines << "  or semantic preservation."
      lines << "- #{blocked + mismatch} languages have no compatible observed toolchain on the"
      lines << "  capture host. Absence is reported as blocked, never as a pass."
      lines << "- No Lean proof, parsed/typed adapter trace, or model-to-source emission is"
      lines << "  claimed by this dashboard."
      lines << ""
      lines.join("\n") + "\n"
    end

    def language_field(snapshot, ml50_id, key)
      snapshot.fetch("languages").find { |language| language.fetch("ml50_id") == ml50_id }.fetch(key)
    end
  end
end
