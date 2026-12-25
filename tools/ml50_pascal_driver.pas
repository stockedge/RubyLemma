program Billing;
{$mode Delphi}
{$R+}{$Q+}
uses SysUtils;
type
  TLevel = (Suspended, Regular, Premium);
  TInvoice = record
    Tier: TLevel;
    Amount: Int64;
    Parts: SmallInt;
  end;
  PInvoice = ^TInvoice;

{FUNCTIONS}

var
  Present, Code, Amount, Parts: Int64;
  Invoice: TInvoice;
  P: PInvoice;
begin
  while not EOF do
  begin
    ReadLn(Present, Code, Amount, Parts);
    if not Valid(Present, Code, Parts) then
    begin
      WriteLn('guard');
      Continue
    end;
    Invoice.Tier := TLevel(Code);
    Invoice.Amount := Amount;
    Invoice.Parts := Parts;
    if Present = 1 then P := @Invoice else P := nil;
    try
      WriteLn(Settle(P))
    except
      on ERangeError do WriteLn('range');
      on EIntOverflow do WriteLn('overflow')
    end
  end
end.
