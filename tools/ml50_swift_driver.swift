precondition(Int.bitWidth == 64)
if CommandLine.arguments.count == 3 {
    print(checked(Int(CommandLine.arguments[1])!, Int(CommandLine.arguments[2])!))
} else {
    while let line = readLine() {
        let values = line.split(separator: " ")
        guard let (k, a, b) = valid(values) else {
            print("guard")
            continue
        }
        let roles: [Role?] = [nil, .member, .reviewer]
        let answer = decide(roles[k], a, b)
        let probe = a.addingReportingOverflow(b)
        let sum = probe.overflow ? "trap" : String(checked(a, b))
        print(answer + " " + sum)
    }
}
