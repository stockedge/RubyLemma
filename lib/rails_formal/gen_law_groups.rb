# frozen_string_literal: true

module RailsFormal
  module GenLawGroups
    module_function

    def summarize(joint)
      return nil unless joint['status'] == 'proved'

      groups = {}

      joint.fetch('candidates').each_with_index do |candidate, index|
        vector = candidate.fetch('weights') + [candidate.fetch('change')]
        divisor = vector.reduce(0) { |gcd, value| gcd.gcd(value) }
        divisor = -divisor if vector.find(&:nonzero?).negative?
        primitive = vector.map { |value| value / divisor }

        group = groups[primitive] ||= {
          'weights' => primitive[0...-1],
          'change' => primitive[-1],
          'indices' => [],
          'multipliers' => []
        }

        group['indices'] << index
        group['multipliers'] << divisor
      end

      { 'distinct_up_to_scaling' => groups.size, 'groups' => groups.values }
    end
  end
end
