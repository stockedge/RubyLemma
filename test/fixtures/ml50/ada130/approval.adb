with Ada.Assertions;
with Ada.Text_IO; use Ada.Text_IO;
with Ada.Integer_Text_IO;

procedure Approval is
   subtype Amount is Integer range 0 .. 1_000;
   type Ticket is mod 256;

   function Approve (Requested, Limit : Amount; Id : Ticket) return Boolean
     with Pre  => Limit > 0,
          Post => Approve'Result = (Requested <= Limit and then Id /= 0)
   is
   begin
      return Requested <= Limit and then Id /= 0;
   end Approve;

   A, B, C : Integer;
begin
   while not End_Of_File loop
      Ada.Integer_Text_IO.Get (A);
      Ada.Integer_Text_IO.Get (B);
      Ada.Integer_Text_IO.Get (C);
      Skip_Line;
      begin
         declare
            Requested : constant Amount := Amount (A);
            Limit     : constant Amount := Amount (B);
            Next_Id   : constant Ticket := Ticket (C) + 1;
            Allowed   : constant Boolean := Approve (Requested, Limit, Next_Id);
         begin
            Put_Line (Boolean'Image (Allowed) & Ticket'Image (Next_Id));
         end;
      exception
         when Constraint_Error => Put_Line ("Constraint_Error");
         when Ada.Assertions.Assertion_Error => Put_Line ("Assertion_Error");
      end;
   end loop;
end Approval;
