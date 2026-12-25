whenever oserror exit failure rollback
whenever sqlerror exit failure rollback
set echo off feedback off heading off verify off define off
set serveroutput on size unlimited
set linesize 200
set sqlblanklines on
begin
  if dbms_db_version.version <> 19 then
    raise_application_error(-20001, 'Oracle Database 19c required');
  end if;
end;
/
create private temporary table ora$ptt_ml50_approval
  (id number(1), cents number(9,0)) on commit drop definition;
declare
-- PROCEDURE
  procedure run_one(p_caller number, p_actor varchar2, p_mills number) is
    v_status varchar2(16);
    v_caller number;
    v_staged number;
    v_count number;
  begin
    savepoint start_case;
    insert into ora$ptt_ml50_approval values (0, p_caller);
    approve(p_actor, p_mills, v_status);
    select max(case when id = 0 then cents end),
           max(case when id = 1 then cents end), count(*)
      into v_caller, v_staged, v_count from ora$ptt_ml50_approval;
    if v_caller is null or v_caller <> p_caller or v_count not in (1, 2) then
      raise_application_error(-20002, 'caller state lost');
    end if;
    dbms_output.put_line(v_status || ' ' || to_char(v_caller, 'TM9') || ' ' ||
                         nvl(to_char(v_staged, 'TM9'), '_'));
    rollback to start_case;
  end;
begin
-- CASES
end;
/
exit success rollback
