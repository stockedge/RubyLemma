# frozen_string_literal: true

module RailsFormal
  # Scope read-only queries to the checkout selected by the caller. A hook
  # may export its own repository and index. Replacement refs can otherwise
  # cause cat-file to return bytes not stored under the requested object ID.
  module CheckoutGit
    ENVIRONMENT = %w[
      GIT_DIR GIT_WORK_TREE GIT_COMMON_DIR GIT_INDEX_FILE GIT_OBJECT_DIRECTORY
      GIT_ALTERNATE_OBJECT_DIRECTORIES GIT_NAMESPACE GIT_PREFIX GIT_SHALLOW_FILE
      GIT_CEILING_DIRECTORIES GIT_CONFIG_PARAMETERS GIT_CONFIG_COUNT GIT_GRAFT_FILE
    ].to_h { |key| [key, nil] }.merge(
      "GIT_OPTIONAL_LOCKS" => "0", "GIT_NO_REPLACE_OBJECTS" => "1"
    ).freeze
  end
end
