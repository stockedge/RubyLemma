class Ghost
  def method_missing(name, *args)
    require "#{name}" if args.empty?
  end
end

Ghost.new.socket
