#!/usr/bin/env ruby
# frozen_string_literal: true

require "net/http"
require "json"
require_relative "../lib/rails_formal/ml50_inventory"

if $PROGRAM_NAME == __FILE__
  inventory = RailsFormal::ML50Inventory
  requests = inventory.gems.map { |entry| entry.fetch("registry") }.uniq.sort
  records = {}
  Net::HTTP.start("rubygems.org", 443, use_ssl: true, open_timeout: 10, read_timeout: 20) do |http|
    requests.each do |url|
      uri = URI(url)
      response = http.get(uri.request_uri, "User-Agent" => "ml50-dependency-inventory/1")
      raise "#{url} returned #{response.code}" unless response.is_a?(Net::HTTPSuccess)
      records[url] = JSON.parse(response.body).slice("name", "version", "platform", "licenses", "sha")
      sleep 0.12
    end
  end
  inventory.gem_components(records)
  File.binwrite(inventory::METADATA, JSON.pretty_generate(records) + "\n")
  puts "Checked #{records.size} RubyGems version records"
end
