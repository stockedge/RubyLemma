# frozen_string_literal: true

# Test-only stand-in for ActionController::API so the controllers can be written exactly as they
# would be inside a Rails app and still be exercised without installing actionpack (no network in
# CI). It models only what the controllers rely on, with Rails' semantics:
# - before_action / skip_before_action (a render inside a before_action halts the chain)
# - rescue_from (subclass handlers first, newest declaration first)
# - render (a second render in one request raises, like Rails)
# - params with indifferent (String/Symbol) key access
# - unknown actions answer 404, like AbstractController::ActionNotFound in production
# Anything else (routing, strong parameters, content negotiation) is intentionally absent.
module ActionController
  class API
    Response = Data.define(:status, :body)
    class DoubleRenderError < StandardError; end

    STATUS_CODES = {
      ok: 200,
      created: 201,
      bad_request: 400,
      unauthorized: 401,
      forbidden: 403,
      not_found: 404,
      conflict: 409,
      unprocessable_content: 422
    }.freeze

    class IndifferentParams < Hash
      def initialize(hash)
        super()
        hash.each { |key, value| store(key.to_s, value) }
      end

      def [](key) = super(key.to_s)
      def key?(key) = super(key.to_s)
      def fetch(key, *default, &block) = super(key.to_s, *default, &block)
    end

    class << self
      def rescue_from(*exception_classes, with:)
        rescue_handlers.unshift([exception_classes, with])
      end

      def before_action(callback_name)
        before_callbacks << callback_name
      end

      def skip_before_action(callback_name, only: nil)
        skipped_callbacks << [callback_name, only&.map(&:to_sym)]
      end

      def rescue_handlers = (@rescue_handlers ||= [])
      def before_callbacks = (@before_callbacks ||= [])
      def skipped_callbacks = (@skipped_callbacks ||= [])

      def action_methods
        public_instance_methods(true) - API.public_instance_methods(true)
      end

      def callback_chain_for(action)
        lineage = ancestors.grep(Class).select { |klass| klass <= API }.reverse
        lineage.each_with_object([]) do |klass, chain|
          chain.concat(klass.before_callbacks)
          klass.skipped_callbacks.each do |name, only|
            chain.delete(name) if only.nil? || only.include?(action)
          end
        end
      end

      def rescue_handler_for(error)
        ancestors.grep(Class).select { |klass| klass <= API }.each do |klass|
          klass.rescue_handlers.each do |exception_classes, handler|
            return handler if exception_classes.any? { |exception_class| error.is_a?(exception_class) }
          end
        end
        nil
      end
    end

    attr_reader :params

    def initialize(params: {}, current_user: nil)
      @params = IndifferentParams.new(params)
      @injected_current_user = current_user
      @response = nil
    end

    def dispatch(action_name)
      action = action_name.to_sym
      return Response.new(status: 404, body: { error: "unknown action" }) unless self.class.action_methods.include?(action)

      begin
        run_action_with_callbacks(action)
      rescue StandardError => e
        handler = self.class.rescue_handler_for(e)
        raise unless handler

        send(handler, e)
      end
      @response
    end

    private

    def run_action_with_callbacks(action)
      self.class.callback_chain_for(action).each do |callback_name|
        send(callback_name)
        return if @response
      end
      public_send(action)
    end

    def render(json:, status: :ok)
      raise DoubleRenderError, "render called twice in one request" if @response

      @response = Response.new(status: STATUS_CODES.fetch(status), body: json)
    end
  end
end

module ActionControllerShim
  # Production hosts implement ApplicationController#current_user themselves (see its comment);
  # the tests supply the signed-in user through the controller constructor instead.
  module InjectedCurrentUser
    private

    def current_user = @injected_current_user
  end
end
