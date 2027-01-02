# frozen_string_literal: true

module AssuranceSnapshot
  # Replay dated captures under the current name only after verifying identity.
  def historical_snapshot(path, catalog)
    snapshot = RailsFormal::AssuranceSync.catalog_file(path)
    old_name = "stockedge/lean-ruby-transpiler"
    assert_equal old_name, snapshot.fetch("repository")
    assert_equal catalog.fetch("github_snapshot").fetch("repository_id"), snapshot.fetch("repository_id")
    snapshot["repository"] = RailsFormal::AssuranceSync::DEFAULT_REPOSITORY
    snapshot["source"] = snapshot.fetch("source").sub(old_name, RailsFormal::AssuranceSync::DEFAULT_REPOSITORY)
    snapshot.fetch("issues").each do |record|
      %w[url api_url].each { |key| record[key] = record.fetch(key).sub(old_name, RailsFormal::AssuranceSync::DEFAULT_REPOSITORY) }
    end
    snapshot
  end
end
