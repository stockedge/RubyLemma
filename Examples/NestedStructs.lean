namespace Examples.NestedStructs

/-- Single-field structure: collapses to its field (`Nat`) in LCNF mono, so it must also collapse as a field of another structure. -/
structure Money where
  cents : Nat
  deriving Repr, BEq

structure Invoice where
  total : Money
  tax : Nat
  deriving Repr, BEq

def invoiceGrandTotalCents (i : Invoice) : Nat := i.total.cents + i.tax

def makeInvoice (cents : Nat) : Invoice := ⟨⟨cents⟩, 1⟩

def addMoney (a b : Money) : Money := ⟨a.cents + b.cents⟩

/-- Collapsed wrapper nested inside a container type. -/
structure Wallet where
  coins : List Money
  owner : String

def sumCoins : List Money → Nat
  | [] => 0
  | m :: rest => m.cents + sumCoins rest

def walletTotalCents (w : Wallet) : Nat := sumCoins w.coins

/-- Wrapper around an ADT field (collapses to the ADT, not to a scalar). -/
inductive Currency where
  | yen
  | usd
  deriving Repr, BEq

structure CurrencyTag where
  currency : Currency

structure Price where
  tag : CurrencyTag
  cents : Nat

def isYenPrice (p : Price) : Bool :=
  match p.tag.currency with
  | .yen => true
  | .usd => false

/-- Prop-carrying wrapper: allowed, but the Prop invariant is not enforced at the Ruby boundary. -/
structure PositiveQuantity where
  amount : Nat
  isPositive : amount > 0

structure OrderLine where
  quantity : PositiveQuantity
  note : String

def orderLineAmount (o : OrderLine) : Nat := o.quantity.amount

end Examples.NestedStructs
