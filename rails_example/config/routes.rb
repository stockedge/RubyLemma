Rails.application.routes.draw do
  get "/leave/balance", to: "leave_requests#balance"
  post "/leave/pending", to: "leave_requests#create"
  post "/leave/pending/:request_id/approve", to: "leave_requests#approve"
  post "/leave/requests", to: "rails_leave_requests#create"
  post "/leave/requests/:request_id/approve", to: "rails_leave_requests#approve"
  post "/payroll/calculate", to: "payroll#calculate"
  post "/documents/perform", to: "documents#perform"
end
