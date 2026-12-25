use std.textio.all;
entity approval is end entity;
architecture test of approval is
begin
  process
    variable days : integer := 500;
    variable row : line;
  begin
    if days <= 500 then write(row, 1); else write(row, 0); end if;
    writeline(output, row);
    wait;
  end process;
end architecture;
