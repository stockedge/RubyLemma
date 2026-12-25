# frozen_string_literal: true

Rails.application.routes.draw do
  post "/requests", to: "requests#create"
end
