# frozen_string_literal: true

class ApplicationController < ActionController::API
  before_action :authenticate_user!

  rescue_from ActiveRecord::RecordNotFound, with: :render_not_found
  rescue_from ArgumentError, TypeError, KeyError, with: :render_bad_request
  rescue_from ApprovalService::ValidationError, with: :render_unprocessable
  rescue_from SyncService::NotApprovedError, with: :render_conflict

  private

  def current_user
    raise NotImplementedError, "host application must implement #current_user"
  end

  def authenticate_user!
    head :unauthorized if current_user.nil?
  end

  def render_not_found(_error = nil)
    render json: { error: "resource not found" }, status: :not_found
  end

  def render_bad_request(_error = nil)
    render json: { error: "invalid input" }, status: :bad_request
  end

  def render_unprocessable(_error = nil)
    render json: { error: "invalid input" }, status: :unprocessable_entity
  end

  def render_conflict(_error = nil)
    render json: { error: "conflict" }, status: :conflict
  end
end
