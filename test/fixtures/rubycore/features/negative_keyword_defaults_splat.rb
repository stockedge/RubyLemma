def load_library(default: "socket", **options)
  require options.fetch(:library, default)
end

load_library(trace: true)
