# frozen_string_literal: true

require "json"
require "digest"
require_relative "canonical"

module ML50
  module Registry
    class InvalidRegistry < StandardError; end

    DEFAULT_PATH = File.expand_path("../../ml50/registry/tiobe_50.json", __dir__)
    ALLOWED_PRIORITIES = %w[P0 P1 P2].freeze
    ALLOWED_DIRECTION_STATUS = %w[supported_subset documented_boundary unsupported].freeze
    # Keep the adapter registry pinned separately from a proposed target change.
    PROVISIONAL_DIGEST = "4fb474a03fae7e88e6c4783299f78fd016d20a56f84f3a88adb05c0cb35d4565"

    module_function

    def load(path = DEFAULT_PATH)
      raise InvalidRegistry, "registry not found: #{path}" unless File.file?(path)

      data = JSON.parse(File.read(path, encoding: "utf-8"))
      validate!(data)
      data
    rescue JSON::ParserError => e
      raise InvalidRegistry, "invalid registry JSON: #{e.message}"
    end

    def validate!(data)
      raise InvalidRegistry, "registry must be an object" unless data.is_a?(Hash)
      raise InvalidRegistry, "unsupported schema_version" unless data["schema_version"] == 1
      raise InvalidRegistry, "wrong kind" unless data["kind"] == "ml50_tiobe_snapshot"
      month = data["snapshot_month"].to_s
      raise InvalidRegistry, "snapshot_month must be YYYY-MM" unless month.match?(/\A\d{4}-\d{2}\z/)

      langs = data["languages"]
      raise InvalidRegistry, "languages must be an Array" unless langs.is_a?(Array)
      raise InvalidRegistry, "expected exactly 50 languages, got #{langs.length}" unless langs.length == 50

      ids = []
      ranks = []
      issue_numbers = []

      langs.each_with_index do |lang, idx|
        raise InvalidRegistry, "language[#{idx}] must be a Hash" unless lang.is_a?(Hash)

        %w[id issue_number priority tiobe_name tiobe_rank snapshot_month dialect oracle_candidate semantics_focus vertical_slice directions].each do |req|
          raise InvalidRegistry, "language[#{idx}] missing #{req}" unless lang.key?(req) && !lang[req].nil?
        end

        id = lang["id"].to_s
        raise InvalidRegistry, "invalid id: #{id.inspect}" if id.strip.empty?
        raise InvalidRegistry, "duplicate language id: #{id}" if ids.include?(id)
        ids << id

        rank = lang["tiobe_rank"]
        raise InvalidRegistry, "invalid rank for #{id}: #{rank.inspect}" unless rank.is_a?(Integer) && rank.between?(1, 50)
        raise InvalidRegistry, "duplicate rank: #{rank}" if ranks.include?(rank)
        ranks << rank

        issue_num = lang["issue_number"]
        raise InvalidRegistry, "invalid issue_number for #{id}" unless issue_num.is_a?(Integer) && issue_num >= 110
        raise InvalidRegistry, "duplicate issue_number: #{issue_num}" if issue_numbers.include?(issue_num)
        issue_numbers << issue_num

        raise InvalidRegistry, "snapshot_month mismatch for #{id}" unless lang["snapshot_month"] == month
        raise InvalidRegistry, "invalid priority for #{id}" unless ALLOWED_PRIORITIES.include?(lang["priority"])

        dirs = lang["directions"]
        raise InvalidRegistry, "directions must be a Hash for #{id}" unless dirs.is_a?(Hash)
        %w[source_to_ir ir_to_source].each do |dir|
          unless ALLOWED_DIRECTION_STATUS.include?(dirs[dir])
            raise InvalidRegistry, "invalid direction status #{dir}=#{dirs[dir].inspect} for #{id}"
          end
        end
      end

      missing_ranks = (1..50).to_a - ranks
      raise InvalidRegistry, "missing ranks: #{missing_ranks.inspect}" unless missing_ranks.empty?
      unless Canonical.sha256(data) == PROVISIONAL_DIGEST
        raise InvalidRegistry, "registry differs from the registered August target"
      end

      true
    end

    def find_language(id_or_rank, path: DEFAULT_PATH)
      data = load(path)
      data.fetch("languages").find do |lang|
        lang["id"] == id_or_rank.to_s || lang["tiobe_rank"] == id_or_rank
      end
    end
  end
end
