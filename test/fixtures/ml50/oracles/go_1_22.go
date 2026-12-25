package main

import (
	"encoding/json"
	"math"
	"os"
)

func divZero() (res string) {
	defer func() {
		if recover() != nil {
			res = "div_by_zero"
		}
	}()
	a, b := int64(1), int64(0)
	_ = a / b
	return ""
}

func main() {
	negThree, three, two, negTwo := int64(-3), int64(3), int64(2), int64(-2)
	maxVal, one := int64(math.MaxInt64), int64(1)
	count := 0
	touch := func() bool {
		count++
		return true
	}
	f := false
	sc := f && touch()
	out := map[string]any{
		"neg_lhs":       negThree / two,
		"neg_rhs":       three / negTwo,
		"zero":          divZero(),
		"max_plus_one":  maxVal + one,
		"null":          nil,
		"short_circuit": []any{sc, count},
		"unicode":       "猫" + "🙂",
	}
	_ = json.NewEncoder(os.Stdout).Encode(out)
}
