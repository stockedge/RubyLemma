# frozen_string_literal: true

class ApplicationController < ActionController::API
  rescue_from ApprovalService::Denied, with: :render_forbidden

  private

  def render_forbidden(_error = nil)
    head :forbidden
  end
end
