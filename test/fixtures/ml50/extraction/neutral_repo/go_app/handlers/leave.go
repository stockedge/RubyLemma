package handlers

import (
	"errors"
	"net/http"
	"strconv"
)

func Approve(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		w.WriteHeader(http.StatusMethodNotAllowed)
		return
	}
	days, err := strconv.Atoi(r.URL.Query().Get("days"))
	if err != nil {
		w.WriteHeader(http.StatusBadRequest)
		return
	}
	result, err := approveLeave(days)
	if err != nil {
		w.WriteHeader(http.StatusUnprocessableEntity)
		return
	}
	w.Write([]byte(result))
}

func approveLeave(days int) (string, error) {
	if days <= 0 {
		return "", errors.New("days must be positive")
	}
	return "approved", nil
}
