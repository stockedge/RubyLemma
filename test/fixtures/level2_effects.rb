module EffectProgram
  def self.lookup(key)
    LeanRuby::Effects.db_read(key)
  end

  def self.fetch(url)
    LeanRuby::Effects.http_get(url)
  end

  def self.health_check
    LeanRuby::Effects.http_get("/health")
  end

  def self.lookup_and_fetch(key, url)
    LeanRuby::Effects.db_read(key)
    LeanRuby::Effects.http_get(url)
  end
end
