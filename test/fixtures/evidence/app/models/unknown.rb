class UnknownModel
  unknown_model_macro :custom_behavior

  def approved?
    invoke_dynamic_policy
  end
end
