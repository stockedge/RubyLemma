#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "../lib/rails_formal/worktree_hygiene_audit"

exit RailsFormal::WorktreeHygieneAudit.cli(ARGV)
