# frozen_string_literal: true

module Rf36LeaveService
  def self.call(connection:, approved:, request_id:, employee_id:)
    connection.transaction do
      connection.select_one("SELECT * FROM leave_requests WHERE id = #{Integer(request_id)}")
      connection.select_one("SELECT * FROM employees WHERE id = #{Integer(employee_id)}")
      if approved
        connection.execute("UPDATE leave_requests SET approved = 1 WHERE id = #{Integer(request_id)}")
      end
      connection.execute("INSERT INTO audits (request_id, approved) VALUES (#{Integer(request_id)}, #{approved ? 1 : 0})")
      raise ActiveRecord::Rollback unless approved
    end
  end
end
