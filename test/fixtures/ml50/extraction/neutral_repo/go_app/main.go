package main

import (
	"example.com/neutralleave/handlers"
	"net/http"
)

func routes() *http.ServeMux {
	mux := http.NewServeMux()
	mux.HandleFunc("/leave/approve", handlers.Approve)
	return mux
}

func main() {
	http.ListenAndServe("127.0.0.1:8080", routes())
}
