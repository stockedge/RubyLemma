function Settle(P: PInvoice): string;
var
  Net, Residue: Int64;
  Share: SmallInt;
begin
  if P = nil then Exit('nil');
  if not (P^.Tier in [Regular, Premium]) then Exit('blocked');
  if P^.Tier = Premium then Net := P^.Amount - 5
  else Net := P^.Amount + 9;
  if P^.Parts = 0 then Exit('zero');
  if (Net = Low(Int64)) and (P^.Parts = -1) then Exit('overflow');
  Share := Net div P^.Parts;
  Residue := Net mod P^.Parts;
  Result := IntToStr(Share) + ' ' + IntToStr(Residue)
end;
