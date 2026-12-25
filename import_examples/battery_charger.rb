# frozen_string_literal: true

# Charging rules for a battery pack. The temperature, pack, charge level and fault latch come from
# the hardware; here they are inputs, and the rules are what gets proved.
class BatteryCharger
  def temperature_safe?
    celsius >= 0 && celsius <= 45
  end

  def cell_millivolts
    case pack&.chemistry
    when :lithium_ion then 4200
    when :lead_acid then 2400
    else 0
    end
  end

  def pack_millivolts
    cell_millivolts * series_cells
  end

  def ready?
    return false if pack.nil? || fault_latched?

    temperature_safe?
  end

  def current_limit_milliamps
    return 0 unless ready?

    charged_percent < 50 ? 1000 : (100 - charged_percent) * 20
  end

  def accepts?(request)
    request.charger_id == id && !request.paused? && request.milliamps <= current_limit_milliamps
  end

  def full?
    charged_percent >= 100
  end
end
