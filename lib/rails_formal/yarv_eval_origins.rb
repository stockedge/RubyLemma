# frozen_string_literal: true
require_relative "yarv_index_sites"

module RailsFormal
  module YarvEvalOrigins
    module_function

    def calls(source)
      sites = {}
      collect = lambda do |node,_|
        loc = node.message_loc
        sites[loc.start_offset] = [loc.start_line,node.location.end_line,node.name.to_s]
      end
      YarvIndexSites.each_site(source,on_eval:collect) { }
      sites
    end

    def validate(root,files,doc)
      raise ArgumentError,"unattributed eval" unless doc.fetch("unbound_eval") == false
      generated,origins,sites = {},{},{}
      doc.fetch("generated").each_with_index do |row,i|
        id,parent,source = row.values_at("id","parent","source")
        raise ArgumentError,"invalid eval ID" unless id == "eval:#{i}" && String === source
        parent_row = origins[parent]
        original = generated[parent] || begin
          raise ArgumentError,"missing eval parent" unless files.key?(parent)
          File.binread(File.join(root,parent)).force_encoding(Encoding::UTF_8)
        end
        digest = Digest::SHA256.hexdigest(original)
        raise ArgumentError,"eval parent changed" unless digest == row["parent_sha256"] && digest == files[parent]
        sites[parent] ||= calls(original)
        first,last,kind = sites[parent].fetch(row.fetch("offset"))
        base = parent_row ? parent_row.fetch("first_line") : 1
        expected = parent_row ? parent_row.fetch("filename") : parent
        unless row["caller"] == expected && row["line"] == first &&
               row.fetch("caller_line").between?(first+base-1,last+base-1)
          raise ArgumentError,"wrong eval location"
        end
        transformed = YarvIndexSites.rewrite(source,id) || source
        raise ArgumentError,"eval compilation mismatch" unless Digest::SHA256.hexdigest(transformed) == row["compiled_sha256"]
        generated[id] = source
        files[id] = Digest::SHA256.hexdigest(source)
        origins[id] = row.except("source").merge("source_sha256"=>files[id],"kind"=>kind,
          "parent_ordinal"=>parent_row && parent_row.fetch("ordinal"))
      end
      ordered = origins.values.sort_by { |r| r.fetch("ordinal") }
      raise ArgumentError,"invalid compilation order" unless ordered.map { |r| r["ordinal"] } == ordered.each_index.to_a
      [generated,ordered]
    end

    def unobserved(root,files,generated,origins)
      seen = origins.to_h { |r| [[r["parent"],r["offset"]],true] }
      files.flat_map do |path,digest|
        source = generated[path] || File.binread(File.join(root,path)).force_encoding(Encoding::UTF_8)
        next [] unless source.b.include?("eval")
        raise ArgumentError,"eval source changed" unless Digest::SHA256.hexdigest(source) == digest
        calls(source).filter_map do |offset,(line,_,kind)|
          next if seen[[path,offset]]
          {"path"=>path,"offset"=>offset,"line"=>line,"kind"=>kind,"status"=>"unknown"}
        end
      end
    end

    def proof(origins)
      return "" if origins.empty?
      parents = origins.map do |r|
        n = r["parent_ordinal"]
        raise ArgumentError unless n.nil? || (Integer === n && n >= 0)
        n ? "some #{n}" : "none"
      end
      "\n-- Origins SHA-256: #{Digest::SHA256.hexdigest(JSON.generate(origins))}\n" \
        "theorem observedEvalOrigins : earlierParents 0 [#{parents.join(', ')}] = true := by rfl\n"
    end
  end
end
