# frozen_string_literal: true

class ApplicationController
  def current_user
    raise NotImplementedError, "host application must supply the current user"
  end
end
