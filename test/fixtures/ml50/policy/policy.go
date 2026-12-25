package main

import (
	"encoding/json"
	"os"
)

func decision(role, amount int64) [4]int64 {
	if (role != 1 && role != 2) || amount < 1 || amount > 1000 {
		return [4]int64{}
	}
	fee := 5 + amount/10
	if amount >= 500 {
		fee -= 2
	}
	if role == 2 || amount <= 500 {
		return [4]int64{1, fee, 1, amount + fee}
	}
	return [4]int64{1, fee, 0, 0}
}

func main() {
	out := json.NewEncoder(os.Stdout)
	for role := int64(-1); role <= 3; role++ {
		for amount := int64(-1); amount <= 1001; amount++ {
			d := decision(role, amount)
			if err := out.Encode([6]int64{role, amount, d[0], d[1], d[2], d[3]}); err != nil {
				panic(err)
			}
		}
	}
}
