# frozen_string_literal: true

module ML50
  # Guards checked-in fixtures and extracted metadata against accidental
  # customer/secret material. This is a narrow pattern check, not a DLP system:
  # it rejects credential-shaped strings, non-example e-mail addresses, private
  # network addresses, and explicit confidentiality markers. The real control is
  # that ML50 only accepts neutral, repository-authored fixtures.
  module DataPolicy
    Finding = Struct.new(:kind, :match, keyword_init: true)

    PATTERNS = {
      "private_key" => /-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----/,
      "aws_access_key" => /\bAKIA[0-9A-Z]{16}\b/,
      "github_token" => /\bgh[pousr]_[A-Za-z0-9]{36,}\b/,
      "slack_token" => /\bxox[baprs]-[A-Za-z0-9-]{10,}\b/,
      "email_address" => /\b[A-Z0-9._%+-]+@([A-Z0-9.-]+\.[A-Z]{2,})\b/i,
      "private_ipv4" => /\b(?:10\.\d{1,3}|192\.168|172\.(?:1[6-9]|2\d|3[01]))\.\d{1,3}\.\d{1,3}\b/,
      "internal_host" => /\b[a-z0-9.-]+\.(?:internal|corp|lan)\b/i,
      "confidential_marker" => /\b(?:CONFIDENTIAL|INTERNAL ONLY|CUSTOMER DATA|DO NOT DISTRIBUTE)\b/i,
      "bearer_token" => /\bBearer\s+[A-Za-z0-9._~+\/=-]{20,}\b/
    }.freeze

    ALLOWED_EMAIL_DOMAINS = %w[example.com example.org example.net example.invalid test invalid localhost].freeze

    module_function

    def findings(text)
      source = text.to_s
      PATTERNS.filter_map do |kind, pattern|
        match = source.match(pattern)
        next if match.nil?
        next if kind == "email_address" && ALLOWED_EMAIL_DOMAINS.include?(match[1].to_s.downcase)

        Finding.new(kind: kind, match: match[0])
      end
    end

    def clean?(text)
      findings(text).empty?
    end

    def assert_clean!(text, label: "content")
      found = findings(text)
      return true if found.empty?

      details = found.map { |finding| "#{finding.kind}=#{finding.match}" }.join(", ")
      raise ArgumentError, "#{label} contains non-neutral data patterns: #{details}"
    end

    # Scans files that a proposal declares as fixtures/evidence. Symlinks are
    # rejected so a neutral path cannot point at data outside the repository.
    def scan_files(paths, root: Dir.pwd)
      Array(paths).filter_map do |relative|
        path = File.expand_path(relative, root)
        next { "path" => relative, "status" => "missing" } unless File.exist?(path)
        next { "path" => relative, "status" => "symlink_rejected" } if File.symlink?(path)
        next { "path" => relative, "status" => "not_a_file" } unless File.file?(path)

        found = findings(File.read(path, encoding: "utf-8"))
        {
          "path" => relative,
          "status" => found.empty? ? "neutral" : "rejected",
          "findings" => found.map { |finding| finding.kind }
        }
      end
    end
  end
end
