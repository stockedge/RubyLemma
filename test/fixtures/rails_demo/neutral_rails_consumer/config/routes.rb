# frozen_string_literal: true

Rails.application.routes.draw do
  post "/requests", to: "requests#create"
  post "/requests/:request_id/approve", to: "requests#approve"
  post "/syncs", to: "syncs#create"
end
