package main

import (
	"encoding/json"
	"fmt"
	"net/http/httptest"
	"testing"
)

func TestApproval(t *testing.T) {
	router := routes()
	for _, days := range []any{1, 0, "bad"} {
		req := httptest.NewRequest("POST", fmt.Sprint("/leave/approve?days=", days), nil)
		out := httptest.NewRecorder()
		router.ServeHTTP(out, req)
		data, err := json.Marshal([]any{days, out.Code, out.Body.String() == "approved"})
		if err != nil {
			t.Fatal(err)
		}
		fmt.Println(string(data))
	}
}
