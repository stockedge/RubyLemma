# frozen_string_literal: true

# SAMPLE ONLY: records live in a process-local Hash and the lock is a process-local Mutex. With
# more than one process neither serializes anything. Replace this with an ActiveRecord model and
# take a row lock (`with_lock`) around "decide and act".
class Document
  class NotFoundError < StandardError; end
  class DuplicateIdError < StandardError; end

  @store = {}
  @store_mutex = Mutex.new

  class << self
    def reset_store!
      @store_mutex.synchronize { @store.clear }
    end

    # Silent overwrite would let anyone who controls an id replace another document.
    def register(doc)
      @store_mutex.synchronize do
        raise DuplicateIdError, "Document #{doc.id} already registered" if @store.key?(doc.id)

        @store[doc.id] = doc
      end
    end

    def find(id)
      key = StrictNat.parse(id, "document id")
      @store_mutex.synchronize do
        @store.fetch(key) { raise NotFoundError, "Document not found" }
      end
    rescue StrictNat::InvalidError
      raise NotFoundError, "Document not found"
    end
  end

  # `amount` is what approving this document would commit. It is stored server-side so a caller
  # cannot probe `approval_limit` by trying different amounts.
  attr_reader :id, :title, :department, :archived, :approval_limit, :amount

  def initialize(id:, title:, department:, archived: false, approval_limit: 0, amount: 0, register_in_store: true)
    @id = LeanRuntime.nat!(id, "id")
    # `find` parses ids through StrictNat, so an id above its limit could be stored but never looked up.
    raise ArgumentError, "id must be at most #{StrictNat::NAT_MAX}" if @id > StrictNat::NAT_MAX
    @title = title
    @department = DepartmentName.normalize(department, "department")
    @archived = archived
    @approval_limit = approval_limit
    @amount = LeanRuntime.nat!(amount, "amount")
    @lock = Mutex.new
    Document.register(self) if register_in_store
  end

  # Authorization and the action it guards must see one consistent snapshot of the document.
  def with_lock(&block)
    @lock.synchronize(&block)
  end

  def to_verified_resource
    Authorization::Resource.new(department, archived, approval_limit)
  end
end
