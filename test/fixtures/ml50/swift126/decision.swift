enum Role {
    case member
    case reviewer
}

final class Audit {
    var visits = 0
}

struct Request {
    var amount: Int
    let audit: Audit
}

func decide(_ role: Role?, _ amount: Int, _ delta: Int) -> String {
    let original = Request(amount: amount, audit: Audit())
    guard let role else { return "missing" }
    var copy = original
    copy.amount = copy.amount &+ delta
    copy.audit.visits += 1
    let approved: Bool
    switch role {
    case .member: approved = copy.amount >= 0 && copy.amount <= 500
    case .reviewer: approved = copy.amount >= 0
    }
    return "\(approved ? 1 : 0) \(original.amount) \(copy.amount) \(original.audit.visits)"
}

func checked(_ amount: Int, _ delta: Int) -> Int {
    amount + delta
}
