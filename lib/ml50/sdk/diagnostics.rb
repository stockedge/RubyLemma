# frozen_string_literal: true

require_relative "version"

module ML50
  module SDK
    # Diagnostics are plain data so they can cross the process boundary.  The
    # code and message are stable; the span is mandatory for adapter-produced
    # source diagnostics.
    module Diagnostics
      module_function

      def build(code:, message:, severity: "error", span: nil, node_id: nil)
        raise ArgumentError, "unknown severity #{severity.inspect}" unless SEVERITIES.include?(severity)

        diagnostic = { "code" => code, "severity" => severity, "message" => message }
        diagnostic["span"] = span if span
        diagnostic["node_id"] = node_id if node_id
        diagnostic
      end

      def error(code, message, span: nil, node_id: nil)
        build(code: code, message: message, severity: "error", span: span, node_id: node_id)
      end

      def unsupported(code, message, span: nil, node_id: nil)
        build(code: code, message: message, severity: "unsupported", span: span, node_id: node_id)
      end

      def info(code, message, span: nil, node_id: nil)
        build(code: code, message: message, severity: "info", span: span, node_id: node_id)
      end

      # Source order, then code, then node id.  Adapters must emit diagnostics
      # through this ordering so repeated runs are byte-identical.
      def sort(diagnostics)
        diagnostics.sort_by do |diagnostic|
          span = diagnostic["span"] || {}
          [
            span.fetch("start_byte", -1),
            span.fetch("start_line", -1),
            diagnostic.fetch("code"),
            diagnostic["node_id"].to_s
          ]
        end
      end

      def codes(diagnostics)
        Array(diagnostics).map { |diagnostic| diagnostic["code"] }
      end
    end
  end
end
