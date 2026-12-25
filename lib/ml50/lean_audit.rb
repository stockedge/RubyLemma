# frozen_string_literal: true

module ML50
  module LeanAudit
    ALLOWED = %w[propext Classical.choice Quot.sound].freeze

    # Consume exactly one #print axioms and one #check per requested declaration.
    # Leave the executable oracle's output for the caller to compare.
    def self.consume(lines, names, namespace:)
      axioms = names.map do |name|
        line = lines.shift.to_s
        match = line.match(/\A'((?:#{Regexp.escape(namespace)}\.)?#{Regexp.escape(name)})' (?:does not depend on any axioms|depends on axioms: \[([\w., ]+)\])\z/)
        raise "unverified declaration: #{line}" unless match && (match[2].to_s.split(", ") - ALLOWED).empty?
        line
      end
      statements = names.zip(axioms).to_h do |name, audit|
        declaration = audit.split("'")[1]
        line = lines.shift.to_s
        raise "missing proposition for #{name}" unless line.match?(/\A#{Regexp.escape(declaration)}[ :]/)
        statement = [line]
        statement << lines.shift while lines.first&.start_with?(" ")
        [name, statement.join("\n")]
      end
      [axioms, statements]
    end
  end
end
