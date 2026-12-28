# frozen_string_literal: true

require "action_controller"
require "digest"
require "json"
require "rack/mock"

target = File.realpath(ARGV.fetch(0))
digest = Digest::SHA256.file(target).hexdigest
require target

class LeaveDecisionController < ActionController::API
  wrap_parameters false

  def create
    args = request.request_parameters.to_hash.transform_keys(&:to_sym)
    required = Rf36NeutralPolicy.method(:approve?).parameters.filter_map { |kind, key| key if kind == :keyreq }
    raise "unexpected request keys" unless args.keys.sort == required.sort
    begin
      allowed = Rf36NeutralPolicy.approve?(**args)
    rescue ArgumentError => error
      return render json: { error_class: error.class.name }, status: 422
    end
    render json: { allowed: allowed }
  end
end

routes = ActionDispatch::Routing::RouteSet.new
routes.draw { post "/leave", to: LeaveDecisionController.action(:create) }
client = Rack::MockRequest.new(routes)
responses = JSON.parse(STDIN.read).transform_values do |call|
  response = client.post("/leave", "CONTENT_TYPE" => "application/json", input: JSON.generate(call))
  [response.status, JSON.parse(response.body)]
end
abort "target changed during observation" unless digest == Digest::SHA256.file(target).hexdigest
puts JSON.generate(target_sha256: digest, responses: responses)
