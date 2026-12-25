class LeavePolicy
  def self.approve?(request_days, balance)
    request_days <= balance
  end
end
