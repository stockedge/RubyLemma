procedure approve(p_actor varchar2, p_mills number, p_status out varchar2) is
  v_amount number(5,2);
  denied exception;
begin
  savepoint before_approval;
  insert into ora$ptt_ml50_approval values (1, 0);
  if p_actor is null or p_mills is null then
    raise denied;
  end if;
  v_amount := round(p_mills / 1000, 2);
  if v_amount <= 0 or v_amount > 500 then
    raise denied;
  end if;
  update ora$ptt_ml50_approval set cents = v_amount * 100 where id = 1;
  p_status := 'approved';
exception
  when denied then
    rollback to before_approval;
    p_status := 'denied';
  when value_error then
    rollback to before_approval;
    p_status := 'overflow';
end approve;
