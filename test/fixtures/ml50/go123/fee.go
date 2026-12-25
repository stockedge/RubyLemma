package main

type Account struct{ Active bool }

func Authorize(actor any, base, parts int) (string, int, int, int) {
	if actor == nil {
		return "absent", 0, 0, 0
	}
	account, ok := actor.(*Account)
	if !ok || account == nil {
		return "invalid", 0, 0, 0
	}
	if !account.Active {
		return "denied", 0, 0, 0
	}
	ledger := []int{0, base, 0}
	left, right := ledger[:2], ledger[1:]
	left[1] += 7
	net := right[0]
	return "paid", net / parts, net % parts, ledger[1]
}
