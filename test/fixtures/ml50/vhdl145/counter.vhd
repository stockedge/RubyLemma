library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.textio.all;

entity counter_test is
end entity;

architecture sim of counter_test is
  signal clk : std_logic := 'U';
  signal q : unsigned(2 downto 0) := "000";
  constant resets : std_logic_vector(0 to 2) := "01X";
begin
  process
    variable v, old_q : unsigned(q'range);
    variable row : line;
  begin
    for n in 0 to 7 loop
      for a in std_logic loop
        for b in std_logic loop
          for r in resets'range loop
            for en in std_logic loop
              q <= to_unsigned(n, q'length);
              clk <= a;
              wait for 1 ns;
              clk <= b;
              wait for 0 ns;
              v := q;
              if rising_edge(clk) then
                if resets(r) = '1' then
                  v := (others => '0');
                elsif en = '1' then
                  v := v + 1;
                end if;
              end if;
              q <= v;
              old_q := q;
              wait for 0 ns;
              write(row, to_integer(old_q));
              write(row, string'(" "));
              write(row, to_integer(v));
              write(row, string'(" "));
              write(row, to_integer(q));
              writeline(output, row);
            end loop;
          end loop;
        end loop;
      end loop;
    end loop;
    wait;
  end process;
end architecture;
