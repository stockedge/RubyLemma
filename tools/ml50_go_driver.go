package main

import (
	"bufio"
	"fmt"
	"os"
	"runtime"
	"strconv"
	"strings"
)

func observe(kind int, base, parts int64) {
	if !Valid(kind, base, parts) {
		fmt.Println("guard")
		return
	}
	var actor any
	switch kind {
	case 1:
		actor = (*Account)(nil)
	case 2:
		actor = "guest"
	case 3:
		actor = &Account{}
	case 4:
		actor = &Account{Active: true}
	}
	defer func() {
		if e := recover(); e != nil {
			err, ok := e.(runtime.Error)
			if !ok || !strings.Contains(err.Error(), "integer divide by zero") {
				panic(e)
			}
			fmt.Println("panic-divzero")
		}
	}()
	fmt.Println(Authorize(actor, int(base), int(parts)))
}

func policy(role, amount int) [4]int {
	account := &Account{Active: (role == 1 || role == 2) && amount >= 1 && amount <= 1000}
	status, units, _, net := Authorize(account, amount-7, 10)
	if status == "denied" {
		return [4]int{}
	}
	if status != "paid" || net != amount {
		panic("unexpected fee state")
	}
	fee := units + 5
	if net >= 500 {
		fee -= 2
	}
	if role == 1 && net > 500 {
		return [4]int{1, fee, 0, 0}
	}
	return [4]int{1, fee, 1, net + fee}
}

func main() {
	if len(os.Args) == 2 && os.Args[1] == "policy" {
		for role := -1; role <= 3; role++ {
			for amount := -1; amount <= 1001; amount++ {
				row := policy(role, amount)
				fmt.Printf("[%d,%d,%d,%d,%d,%d]\n", role, amount, row[0], row[1], row[2], row[3])
			}
		}
		return
	}
	fmt.Println(strconv.IntSize)
	r := bufio.NewReader(os.Stdin)
	var size int
	if _, err := fmt.Fscan(r, &size); err != nil {
		panic(err)
	}
	for i := 0; i < size; i++ {
		var kind int
		var base, parts int64
		if _, err := fmt.Fscan(r, &kind, &base, &parts); err != nil {
			panic(err)
		}
		observe(kind, base, parts)
	}
}
