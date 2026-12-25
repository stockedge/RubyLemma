package fixture

func Eval() int64 {
	var bucket int64 = 50
	var discount int64 = 2
	var fee int64 = 5 + bucket - discount
	return fee
}
