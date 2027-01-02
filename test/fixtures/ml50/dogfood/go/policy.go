package main

func decision(role, amount int) [6]int {
	fee := amount/10 + 3
	if amount < 375 {
		fee += 2
	}
	row := [6]int{role, amount, 0, 0, fee, 0}
	if amount >= 1 && amount <= 750 && (role == 1 || role == 2) {
		row[2] = 1
		if role == 2 || amount <= 250 {
			row[3] = 1
			row[5] = amount + fee
		}
	}
	return row
}
