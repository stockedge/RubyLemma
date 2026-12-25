Rails.application.routes.draw do
  resources :leave_requests, only: [:index]
  post "/leave_requests/:id/approve", to: "leave_requests#approve"
end
