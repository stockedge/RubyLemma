# frozen_string_literal: true

require "open3"
require "rbconfig"

module RailsRubyBin
  module_function

  def resolve(root)
    explicit = ENV["RAILS_REPLAY_RUBY_BIN"] || ENV["RAILS_RUBY_BIN"]
    return explicit unless explicit.to_s.empty?

    lock = File.join(root, "rails_example/Gemfile.lock")
    if File.file?(lock) && File.read(lock) =~ /^RUBY VERSION\s+ruby (\d+\.\d+\.\d+)/
      locked = Regexp.last_match(1)
      if RUBY_VERSION != locked
        candidate = via_mise(locked)
        return candidate if candidate
        fallback = fallback_candidate(locked)
        return fallback if fallback
      end
    end

    RbConfig.ruby
  end

  def via_mise(locked)
    out, status = Open3.capture2("mise", "where", "ruby@#{locked}")
    candidate = File.join(out.strip, "bin", "ruby")
    status.success? && File.executable?(candidate) ? candidate : nil
  rescue Errno::ENOENT
    nil
  end

  def fallback_candidate(locked)
    major_minor = locked.split(".")[0, 2].join(".")
    candidates = []
    if Gem.win_platform?
      candidates << "C:/Ruby#{major_minor.delete('.')}-x64/bin/ruby.exe"
      candidates << "C:/Ruby#{major_minor}/bin/ruby.exe"
    end
    home = Dir.home rescue nil
    if home
      candidates << File.join(home, ".rbenv/versions/#{locked}/bin/ruby")
      candidates << File.join(home, ".asdf/installs/ruby/#{locked}/bin/ruby")
      candidates << File.join(home, ".local/share/mise/installs/ruby/#{locked}/bin/ruby")
    end
    candidates.each do |candidate|
      next unless File.file?(candidate)

      out, status = Open3.capture2(candidate, "-e", "print RUBY_VERSION")
      return candidate if status.success? && out.strip == locked
    rescue SystemCallError
      next
    end
    nil
  end
end
