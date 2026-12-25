import Rails.PersistedUpdate

open Rails.PersistedUpdate

def original : Row := [("closed", "false"), ("units", "2")]
def changes : Row := [("units", "4")]
def saved : Row := [("closed", "false"), ("units", "4")]
def unexpected : Row := [("closed", "true"), ("units", "4")]

example : agrees original changes saved original true true 1 1 = true := by decide
example : agrees original changes unexpected original true true 1 1 = false := by decide
example : agrees original changes original original false false 1 1 = true := by decide
example : agrees original changes saved original false false 1 1 = false := by decide
example : agrees original changes saved saved true true 1 1 = false := by decide
example : agrees original changes saved original true true 1 2 = false := by decide

example : availableTo [(1, "x"), (2, "y")] 1 "x" = true := by decide
example : availableTo [(1, "x"), (2, "y")] 2 "x" = false := by decide
example : availableTo [(1, "x"), (2, "y")] 2 "z" = true := by decide

def otherRows : Row := [("audit_entries", "first"), ("reservations", "other")]
def changedRows : Row := [("audit_entries", "second"), ("reservations", "other")]
example : framed true otherRows otherRows otherRows = true := by decide
example : framed true otherRows changedRows otherRows = false := by decide
example : framed true otherRows otherRows changedRows = false := by decide
example : framed false otherRows otherRows otherRows = false := by decide

example : committed original changes saved otherRows otherRows true true 1 1 = true := by decide
example : committed original changes saved otherRows changedRows true true 1 1 = false := by decide
example : committed original changes original otherRows otherRows false false 1 1 = true := by decide
example : committed original changes saved otherRows otherRows false false 1 1 = false := by decide
