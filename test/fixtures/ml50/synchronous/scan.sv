`timescale 1ns/1ps
module scan_unit #(parameter BUG = 0) (
  input wire sample, compute, publish,
  input wire [2:0] pins,
  output reg [2:0] image,
  output wire [4:0] state
);
  reg first, second, lamp;
  reg [1:0] age;
  wire [2:0] input_word = BUG == 1 ? pins : image;
  assign state = {first, second, age, lamp};

  always @(posedge sample) image <= pins;

  always @(posedge compute) begin
    if (input_word[2] && !(BUG == 3 && input_word[1])) begin
      first <= 0;
      second <= 0;
      age <= 0;
    end else if (input_word[1]) begin
      first <= input_word[0];
      second <= BUG == 2 ? input_word[0] : first;
      if (!input_word[0]) age <= 0;
      else if (age < 2 || BUG == 4) age <= age + 1;
    end
  end

  always @(posedge publish) lamp <= (age == 2);
endmodule

module bench;
  reg sample = 0, compute = 0, publish = 0;
  reg [2:0] pins;
  wire [2:0] image[0:4];
  wire [4:0] state[0:4];
  genvar b;
  generate for (b=0; b<5; b=b+1) begin: units
    scan_unit #(b) dut(sample, compute, publish, pins, image[b], state[b]);
  end endgenerate
  integer seq, idx;
  reg [4:0] before_state, work_state;
  task cycle(input [2:0] value, input report);
    begin
      pins = value;
      #1 sample = 1;
      #1 sample = 0;
      before_state = state[0];
      if (report) pins = ~value;
      #1 compute = 1;
      #1 compute = 0;
      work_state = state[0];
      #1 publish = 1;
      #1 publish = 0;
      if (report)
        $display("%0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d",
          seq,idx,$time,image[0],pins,before_state,work_state,state[0],
          state[1],state[2],state[3],state[4]);
    end
  endtask
  initial begin
    for (seq=0; seq<4096; seq=seq+1) begin
      cycle(3'b100,0);
      for (idx=0; idx<4; idx=idx+1) cycle(seq >> (3*idx),1);
    end
  end
endmodule
