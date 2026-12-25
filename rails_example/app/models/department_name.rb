# frozen_string_literal: true

# Single entry point for turning a department name from outside (HR import, form, API) into the
# string that Lean's `DepartmentId` compares. Lean compares byte-exactly and never normalizes, so
# every department that reaches `Authorization` must have been through `normalize`; the models
# (Employee, Document) do it once in their constructors and the rest of the app only handles the
# normalized value.
module DepartmentName
  class InvalidError < StandardError; end

  module_function

  # NFKC folds full-width letters and the ideographic space (U+3000), which Japanese input methods
  # produce routinely, into their ASCII forms; case folding then makes "HR", "Hr" and "ＨＲ" one
  # department. The error message carries only the field name, never the offending value.
  def normalize(raw, field_name)
    unless LeanRuntime::INSTANCE_OF.bind_call(raw, String) && raw.encoding == Encoding::UTF_8 && raw.valid_encoding?
      raise InvalidError, "#{field_name} must be a valid UTF-8 String"
    end

    normalized = raw.unicode_normalize(:nfkc).strip.downcase(:fold)
    raise InvalidError, "#{field_name} must not be blank" if normalized.empty?

    normalized.freeze
  end
end
