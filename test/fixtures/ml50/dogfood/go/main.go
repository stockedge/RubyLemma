package main

import (
	"bufio"
	"encoding/json"
	"fmt"
	"os"
	"strconv"
	"strings"
)

func reject() {
	fmt.Fprintln(os.Stderr, "expected role 0..3 and amount 0..751")
	os.Exit(2)
}

func main() {
	var rows [][6]int
	scanner := bufio.NewScanner(os.Stdin)
	for scanner.Scan() {
		roleText, amountText, ok := strings.Cut(scanner.Text(), " ")
		role, errRole := strconv.Atoi(roleText)
		amount, errAmount := strconv.Atoi(amountText)
		if !ok || errRole != nil || errAmount != nil || roleText != strconv.Itoa(role) ||
			amountText != strconv.Itoa(amount) || role < 0 || role > 3 || amount < 0 || amount > 751 {
			reject()
		}
		rows = append(rows, decision(role, amount))
	}
	if scanner.Err() != nil || len(rows) == 0 {
		reject()
	}
	encoder := json.NewEncoder(os.Stdout)
	for _, row := range rows {
		if err := encoder.Encode(row); err != nil {
			panic(err)
		}
	}
}
