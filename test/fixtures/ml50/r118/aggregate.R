function(x, y, k, z) {
  v <- x + y
  list(sum(v, na.rm = TRUE), sum(is.na(v)), v[k], sum(is.na(z)), sum(is.nan(z)))
}
