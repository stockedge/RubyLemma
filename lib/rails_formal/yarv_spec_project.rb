# frozen_string_literal: true
require "prism"
require "digest"
require "json"
require "pathname"

module RailsFormal
  # Snapshot spec files once. Never require, load or evaluate the application's code.
  class YarvSpecProject
    attr_reader :manifest, :nodes, :digest, :issues

    def initialize(root,diagnostic:false)
      dir = File.join(File.realpath(root),"spec")
      raise ArgumentError,"expected a spec directory" unless File.directory?(dir) && !File.symlink?(dir)
      @root = File.realpath(dir)
      files = {}
      scan(@root,"spec",files)
      entries = files.keys.grep(/_spec\.rb\z/).sort
      raise ArgumentError,"no *_spec.rb files" if entries.empty?
      @issues = []
      @diagnostic = diagnostic
      preloads = options(File.join(root,".rspec"),files)
      @nodes = {}
      @imports = {}
      pending = entries.dup
      until pending.empty?
        file = pending.shift
        next if @nodes.key?(file)
        (@sources ||= {})[file] = files.fetch(file).freeze
        parsed = Prism.parse(@sources.fetch(file))
        issue(file,parsed.errors.first.location.start_line,"invalid Ruby") unless parsed.success?
        @imports[file] = entries.include?(file) ? preloads.dup : []
        @nodes[file] = parsed.value.statements.body.reject do |node|
          next false unless Prism::CallNode === node && %i[require require_relative].include?(node.name)
          begin
            target = dependency(file,node,files)
            @imports[file] << target if target
          rescue ArgumentError => e
            issue(file,node.location.start_line,e.message)
            arg = node.arguments&.arguments&.first
            @issues.last["import"] = arg.unescaped if Prism::StringNode === arg
          end
          true
        end
        @imports[file].uniq!
        pending.concat(@imports[file])
      end
      hashes = @nodes.keys.sort.to_h { |file| [file,Digest::SHA256.hexdigest(files.fetch(file))] }
      @manifest = {"entries"=>entries,"imports"=>@imports,"sha256"=>hashes,
                   "unreferenced"=>(files.keys - @nodes.keys).sort}
      @manifest["options_sha256"] = @options_hash if @options_hash
      @digest = Digest::SHA256.hexdigest(JSON.generate(@manifest))
    end

    def source_for(file)
      @nodes.fetch(file)
      @sources.fetch(file)
    end

    def visible_from(file)
      seen = {}
      todo = [file]
      until todo.empty?
        key = todo.pop
        next if seen[key]
        seen[key] = true
        todo.concat(@imports.fetch(key))
      end
      seen
    end

    def isolate(entry)
      raise ArgumentError unless manifest["entries"].include?(entry)
      visible = visible_from(entry)
      dup.restrict(entry,visible.keys)
    end

    protected

    def restrict(entry,files)
      @nodes = @nodes.slice(*files)
      @imports = @imports.slice(*files)
      @issues = @issues.select { |item| item["file"] == ".rspec" || @nodes.key?(item["file"]) }
      @manifest = @manifest.merge("entries"=>[entry],"imports"=>@imports,
        "sha256"=>@manifest["sha256"].slice(*files),"excluded"=>@manifest["sha256"].keys - files)
      @digest = Digest::SHA256.hexdigest(JSON.generate(@manifest))
      self
    end

    private

    def issue(file,line,reason)
      raise ArgumentError,reason unless @diagnostic
      @issues << {"file"=>file,"line"=>line,"reason"=>reason}
    end

    def options(path,files)
      raise ArgumentError,"linked .rspec" if File.symlink?(path)
      return [] unless File.exist?(path)
      raise ArgumentError,"invalid .rspec" unless File.file?(path)
      bytes = File.binread(path)
      @options_hash = Digest::SHA256.hexdigest(bytes)
      bytes.lines.each_with_index.filter_map do |line,i|
        text = line.strip
        next if text.empty? || text.start_with?("#")
        match = /\A(?:--require(?:=|\s+)|-r\s*)([a-zA-Z0-9_.\/-]+)\z/.match(text)
        if match
          name = match[1]
          next if %w[rspec rspec/core rspec/expectations].include?(name)
          target = name.start_with?("./") ? name.delete_prefix("./") : "spec/#{name}"
          target += ".rb" unless target.end_with?(".rb")
          next target if files.key?(target)
        end
        issue(".rspec",i+1,"unsupported RSpec option or missing preload")
        nil
      end
    end


    def scan(dir,prefix,files)
      Dir.children(dir).sort.each do |name|
        absolute = File.join(dir,name)
        relative = "#{prefix}/#{name}"
        raise ArgumentError,"linked spec path: #{relative}" if File.symlink?(absolute)
        real = File.realpath(absolute)
        raise ArgumentError,"path outside spec" unless real.start_with?(@root + "/")
        if File.directory?(absolute)
          scan(absolute,relative,files)
        elsif name.end_with?(".rb")
          raise ArgumentError,"not a regular file: #{relative}" unless File.file?(absolute)
          files[relative] = File.binread(absolute)
        end
      end
    end

    def dependency(file,node,files)
      args = node.arguments&.arguments
      unless !node.receiver && !node.block && args&.one? && Prism::StringNode === args.first
        raise ArgumentError,"dynamic import at #{file}:#{node.location.start_line}"
      end
      name = args.first.unescaped
      return nil if node.name == :require && %w[rspec rspec/core rspec/expectations].include?(name)
      raise ArgumentError,"invalid import at #{file}" if name.empty? || name.match?(/[\\:\x00]|\A\//)
      if node.name == :require && name.start_with?("./","../")
        raise ArgumentError,"working-directory-dependent import at #{file}:#{node.location.start_line}"
      end
      base = node.name == :require_relative ? File.dirname(file) : "spec"
      name += ".rb" unless name.end_with?(".rb")
      target = Pathname.new(File.join(base,name)).cleanpath.to_s
      unless target.start_with?("spec/") && files.key?(target)
        raise ArgumentError,"unresolved import at #{file}:#{node.location.start_line}"
      end
      target
    end
  end
end
