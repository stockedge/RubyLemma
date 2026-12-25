stopifnot(as.character(getRversion()) == "4.5.2")
args <- commandArgs(TRUE)
src <- readLines(args[2L], warn = FALSE)
ast <- parse(text = src, keep.source = FALSE)
stopifnot(length(ast) == 1L)
if (args[1L] == "lower") {
  ref <- parse(text = c("function(x, y, k, z) {", "v <- x + y",
    "list(sum(v, na.rm = TRUE), sum(is.na(v)), v[k], sum(is.na(z)), sum(is.nan(z)))",
    "}"), keep.source = FALSE)
  if (!identical(ref, ast)) stop("unsupported AST")
  data <- utils::getParseData(parse(text = src, keep.source = TRUE))
  if (any(data$token == "COMMENT")) stop("unsupported AST")
  fields <- as.list(ast[[1]][[3]][[3]])[-1]
  for (op in fields) cat(deparse1(op), "\n", sep = "")
  for (j in which(data$terminal)) {
    cat(data$line1[j], data$col1[j], data$line2[j], data$col2[j], data$text[j], "\n", sep = "|")
  }
  quit()
}
f <- eval(ast, baseenv())
if (args[1L] == "guards") {
  invalid <- list(list(1,1L,1L,0), list(1L,1,1L,0), list(1L,1L,0L,0),
                  list(1L,1L,NA_integer_,0), list(1L,1L,-1L,0), list(1L,1L,1L,0L),
                  list(integer(9),1L,1L,0), list(1L,integer(9),1L,0),
                  list(1L,1L,1L,double(9)), list(1L,1L,1:2,0))
  for (j in seq_along(invalid)) {
    row <- invalid[[j]]
    msg <- tryCatch({do.call(f,row); ""}, error = conditionMessage)
    stopifnot(endsWith(msg, "is not TRUE"))
    cat(j, " ", msg, "\n", sep = "")
  }
  quit()
}
decode <- function(s, real = FALSE) {
  if (s == "-") return(if (real) numeric() else integer())
  a <- strsplit(s, ",", fixed = TRUE)[[1]]
  a[a == "_"] <- NA_character_
  if (real) as.double(a) else as.integer(a)
}
run <- function(line) {
  a <- strsplit(line, " ", fixed = TRUE)[[1]]
  warnings <- c("longer object length is not a multiple of shorter object length",
                "NAs produced by integer overflow")
  flags <- integer(2)
  out <- withCallingHandlers(f(decode(a[1]), decode(a[2]), as.integer(a[3]), decode(a[4], TRUE)),
    warning = function(w) {
      i <- match(conditionMessage(w), warnings)
      stopifnot(!is.na(i), flags[i] == 0L)
      flags[i] <<- 1L
      invokeRestart("muffleWarning")
    })
  stopifnot(length(out) == 5L, all(lengths(out) == 1L))
  cat(paste(vapply(c(out, as.list(flags)), function(v)
    if (is.na(v)) "_" else sprintf("%.0f", v), character(1)), collapse = " "), "\n", sep = "")
}
for (line in readLines(file("stdin"))) run(line)
