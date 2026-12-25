# frozen_string_literal: true

class ApplicationController < ActionController::API
  private

  def current_user
    request.env["rf03.current_user"]
  end
end
