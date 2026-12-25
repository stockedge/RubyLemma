# frozen_string_literal: true

class DocumentsController < ApplicationController
  def perform
    document = Document.find(required_param(:document_id))

    document.with_lock do
      role = current_user.to_verified_role
      resource = document.to_verified_resource

      # Not being allowed to read means the document does not exist as far as this caller is
      # concerned. This check comes before parsing any other parameter, so neither the status
      # (404 vs 403) nor a validation error (400) reveals whether an id is taken.
      raise Document::NotFoundError unless Authorization.authorize(role, Authorization::Action::Read.new, resource)

      action_name = required_param(:action_type).to_s
      # The amount comes from the stored document: a caller-chosen amount would let them
      # binary-search `approval_limit` through 200/403 responses.
      action =
        case action_name
        when "read" then Authorization::Action::Read.new
        when "approve" then Authorization::Action::Approve.new(document.amount)
        when "delete" then Authorization::Action::Delete.new
        else raise BadInputError, "unknown action_type"
        end

      allowed = Authorization.authorize(role, action, resource)
      render(
        json: { allowed: allowed, document_id: document.id, action: action_name },
        status: allowed ? :ok : :forbidden
      )
    end
  end
end
