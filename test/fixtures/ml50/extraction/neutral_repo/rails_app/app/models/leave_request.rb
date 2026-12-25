class LeaveRequest < ApplicationRecord
  belongs_to :employee
  def approve!
    update!(approved: true)
  end
  validates :days, numericality: { greater_than: 0, less_than_or_equal_to: 365 }
  validates :reason, presence: true
end
