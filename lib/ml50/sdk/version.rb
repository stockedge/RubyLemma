# frozen_string_literal: true

module ML50
  module SDK
    SDK_VERSION = "1.0.0"
    IR_SCHEMA_VERSION = "ml50.ir/1"
    REQUEST_SCHEMA_VERSION = "ml50.adapter-request/1"
    LIR_SCHEMA_VERSION = "ml50.lir/1"
    EVIDENCE_SCHEMA_VERSION = "ml50.adapter-evidence/1"
    RESULT_SCHEMA_VERSION = "ml50.sdk-result/1"
    CAPABILITIES_SCHEMA_VERSION = "ml50.capabilities/1"
    PROTOCOL_VERSION = 1
    VERSION_ERRORS = %w[E_UNSUPPORTED_SCHEMA_VERSION E_UNSUPPORTED_PROTOCOL_VERSION E_UNSUPPORTED_LIR_VERSION].freeze
    NODE_HASH_SCHEMA = "ml50.node/1"

    STAGES = %w[parse typecheck diagnostics lower emit execute all].freeze
    ADAPTER_STATUSES = %w[ok rejected unsupported blocked].freeze
    NODE_KINDS = %w[program let variable literal binary].freeze
    SYMBOL_ROLES = %w[definition reference operator none].freeze
    TYPE_KINDS = %w[integer string boolean unit unknown].freeze
    LIR_OPS = %w[const load binary unary store return].freeze
    SEVERITIES = %w[error warning info unsupported].freeze

    # Exit codes are part of the CLI contract. 124 is reserved for a timeout and
    # must never be collapsed into a failure or a success.
    EXIT_OK = 0
    EXIT_REJECTED = 2
    EXIT_UNSUPPORTED_VERSION = 3
    EXIT_UNSUPPORTED = 4
    EXIT_BLOCKED = 5
    EXIT_PROTOCOL_ERROR = 65
    EXIT_CRASH = 70
    EXIT_TIMEOUT = 124
  end
end
