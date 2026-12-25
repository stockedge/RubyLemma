# frozen_string_literal: true

class PayrollController < ApplicationController
  PAYROLL_LEDGER = Authorization::Resource.new(DepartmentName.normalize("finance", "payroll department"), false, 2_000_000)
  DEFAULT_TAX_PERCENT = 20

  def calculate
    # Authorize the caller before parsing or running payroll math, so an unauthorized caller
    # learns nothing about which inputs are valid.
    unless Authorization.authorize(current_user.to_verified_role, Authorization::Action::Approve.new(0), PAYROLL_LEDGER)
      return render(json: { error: "forbidden" }, status: :forbidden)
    end

    target = Employee.find(required_param(:employee_id))
    overtime_hours = parse_strict_nat(params.fetch(:overtime_hours, 0), "overtime_hours")
    deduction = parse_strict_nat(params.fetch(:deduction, 0), "deduction")

    input = Payroll::PayrollInput.new(
      target.to_verified_employment_type,
      target.base_monthly,
      overtime_hours,
      target.overtime_rate,
      DEFAULT_TAX_PERCENT,
      deduction
    )
    slip = Payroll.calculate_pay_slip(input)

    # Enforce the Lean-verified approval cap against the actual gross pay.
    unless Authorization.authorize(
      current_user.to_verified_role,
      Authorization::Action::Approve.new(slip.gross_pay),
      PAYROLL_LEDGER
    )
      return render(json: { error: "forbidden" }, status: :forbidden)
    end

    render(
      json: {
        employee_id: target.id,
        gross_pay: slip.gross_pay,
        tax_amount: slip.tax_amount,
        net_pay: slip.net_pay
      },
      status: :ok
    )
  end
end
