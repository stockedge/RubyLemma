# frozen_string_literal: true

require "digest"

# Neutral business fixture for the #59 closed loop. These are deliberately
# different implementations of the same candidate pair so a test can show that
# resynthesis follows the measured implementation, not a hand-written label.
module NeutralSynthesisFixture
  module AllowByAdmin
    IMPLEMENTATION = "admin"
    module_function

    def allow?(admin:, active:)
      admin
    end

    def digest
      Digest::SHA256.hexdigest("neutral_synthesis_fixture:#{IMPLEMENTATION}")
    end
  end

  module AllowByAdminAndActive
    IMPLEMENTATION = "admin and active"
    module_function

    def allow?(admin:, active:)
      admin && active
    end

    def digest
      Digest::SHA256.hexdigest("neutral_synthesis_fixture:#{IMPLEMENTATION}")
    end
  end
end
