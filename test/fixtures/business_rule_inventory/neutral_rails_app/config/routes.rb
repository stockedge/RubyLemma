Rails.application.routes.draw do
  get "/leave/balance", to: "leave_requests#balance"
  post "/leave/requests", to: "leave_requests#create"
  post "/leave/requests/:request_id/approve", to: "leave_requests#approve"
end
