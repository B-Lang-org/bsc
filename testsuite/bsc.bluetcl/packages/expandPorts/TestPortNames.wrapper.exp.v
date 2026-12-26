// autocreated by expandPorts.tcl 2.0 and portUtil.tcl 2.0
module mkTestPortNames_expanded (
    CLK,
    RST_N,
    RDY_results,
    EN_results,
    size_hi,
    size_lo,
    type,
    RDY_result,
    result,
    RDY_args,
    args,
    args_1,
    RDY_enable,
    EN_enable,
    RDY_ready,
    ready,
    RDY_clock,
    clock,
    RDY_reset,
    reset,
    RDY_method,
    method,
    RDY_nan,
    not_a_number,
    RDY_lanes_0_swap,
    EN_lanes_0_swap,
    first_hi,
    first_lo,
    lanes_0_swap_tag,
    lanes_0_swap_1_data_hi,
    lanes_0_swap_1_data_lo,
    lanes_0_swap_1_tag,
    RDY_lanes_1_swap,
    EN_lanes_1_swap,
    lanes_1_swap_data_hi,
    lanes_1_swap_data_lo,
    lanes_1_swap_tag,
    lanes_1_swap_1_data_hi,
    lanes_1_swap_1_data_lo,
    lanes_1_swap_1_tag );

  input CLK;
  input RST_N;

  // ====================
  // Method = results
  //   ready  => RDY_results            1   Bit#(1)
  //   enable => EN_results             1   Bit#(1)
  //   result => size                   8   ActionValue#(TestPortNames::Fields)
  //   result => type                   4   ActionValue#(Bit#(4))
  output  RDY_results;
  input  EN_results;
  output  [ 4 : 0 ] size_hi;  // size[7:3]
  output  [ 2 : 0 ] size_lo;  // size[2:0]
  output  [ 3 : 0 ] type;

  // ====================
  // Method = result
  //   ready  => RDY_result             1   Bit#(1)
  //   result => result                 8   Bit#(8)
  output  RDY_result;
  output  [ 7 : 0 ] result;

  // ====================
  // Method = args
  //   ready  => RDY_args               1   Bit#(1)
  //   result => args                   3   Bit#(3)
  //   input  => args_1                 3   Bit#(3)
  output  RDY_args;
  output  [ 2 : 0 ] args;
  input  [ 2 : 0 ] args_1;

  // ====================
  // Method = enable
  //   ready  => RDY_enable             1   Bit#(1)
  //   enable => EN_enable              1   Bit#(1)
  output  RDY_enable;
  input  EN_enable;

  // ====================
  // Method = ready
  //   ready  => RDY_ready              1   Bit#(1)
  //   result => ready                  1   Bool
  output  RDY_ready;
  output  ready;

  // ====================
  // Method = clock
  //   ready  => RDY_clock              1   Bit#(1)
  //   result => clock                  2   Bit#(2)
  output  RDY_clock;
  output  [ 1 : 0 ] clock;

  // ====================
  // Method = reset
  //   ready  => RDY_reset              1   Bit#(1)
  //   result => reset                  3   Bit#(3)
  output  RDY_reset;
  output  [ 2 : 0 ] reset;

  // ====================
  // Method = method
  //   ready  => RDY_method             1   Bit#(1)
  //   result => method                 4   Bit#(4)
  output  RDY_method;
  output  [ 3 : 0 ] method;

  // ====================
  // Method = nan
  //   ready  => RDY_nan                1   Bit#(1)
  //   result => nan                    5   Bit#(5)
  output  RDY_nan;
  output  [ 4 : 0 ] not_a_number;  // nan[4:0]

  // ====================
  // Method = lanes_0_swap
  //   ready  => RDY_lanes_0_swap       1   Bit#(1)
  //   enable => EN_lanes_0_swap        1   Bit#(1)
  //   result => lanes_0_swap_data      8   ActionValue#(TestPortNames::Fields)
  //   result => lanes_0_swap_tag       4   ActionValue#(Bit#(4))
  //   input  => lanes_0_swap_1_data    8   TestPortNames::Fields
  //   input  => lanes_0_swap_1_tag     4   Bit#(4)
  output  RDY_lanes_0_swap;
  input  EN_lanes_0_swap;
  output  [ 4 : 0 ] first_hi;  // lanes_0_swap_data[7:3]
  output  [ 2 : 0 ] first_lo;  // lanes_0_swap_data[2:0]
  output  [ 3 : 0 ] lanes_0_swap_tag;
  input  [ 4 : 0 ] lanes_0_swap_1_data_hi;
  input  [ 2 : 0 ] lanes_0_swap_1_data_lo;
  input  [ 3 : 0 ] lanes_0_swap_1_tag;

  // ====================
  // Method = lanes_1_swap
  //   ready  => RDY_lanes_1_swap       1   Bit#(1)
  //   enable => EN_lanes_1_swap        1   Bit#(1)
  //   result => lanes_1_swap_data      8   ActionValue#(TestPortNames::Fields)
  //   result => lanes_1_swap_tag       4   ActionValue#(Bit#(4))
  //   input  => lanes_1_swap_1_data    8   TestPortNames::Fields
  //   input  => lanes_1_swap_1_tag     4   Bit#(4)
  output  RDY_lanes_1_swap;
  input  EN_lanes_1_swap;
  output  [ 4 : 0 ] lanes_1_swap_data_hi;  // lanes_1_swap_data[7:3]
  output  [ 2 : 0 ] lanes_1_swap_data_lo;  // lanes_1_swap_data[2:0]
  output  [ 3 : 0 ] lanes_1_swap_tag;
  input  [ 4 : 0 ] lanes_1_swap_1_data_hi;
  input  [ 2 : 0 ] lanes_1_swap_1_data_lo;
  input  [ 3 : 0 ] lanes_1_swap_1_tag;


  wire   RDY_results;
  wire   [ 4 : 0 ] size_hi;  // size[7:3]
  wire   [ 2 : 0 ] size_lo;  // size[2:0]
  wire   [ 3 : 0 ] type;
  wire   RDY_result;
  wire   [ 7 : 0 ] result;
  wire   RDY_args;
  wire   [ 2 : 0 ] args;
  wire   RDY_enable;
  wire   RDY_ready;
  wire   ready;
  wire   RDY_clock;
  wire   [ 1 : 0 ] clock;
  wire   RDY_reset;
  wire   [ 2 : 0 ] reset;
  wire   RDY_method;
  wire   [ 3 : 0 ] method;
  wire   RDY_nan;
  wire   [ 4 : 0 ] not_a_number;  // nan[4:0]
  wire   RDY_lanes_0_swap;
  wire   [ 4 : 0 ] first_hi;  // lanes_0_swap_data[7:3]
  wire   [ 2 : 0 ] first_lo;  // lanes_0_swap_data[2:0]
  wire   [ 3 : 0 ] lanes_0_swap_tag;
  wire   RDY_lanes_1_swap;
  wire   [ 4 : 0 ] lanes_1_swap_data_hi;  // lanes_1_swap_data[7:3]
  wire   [ 2 : 0 ] lanes_1_swap_data_lo;  // lanes_1_swap_data[2:0]
  wire   [ 3 : 0 ] lanes_1_swap_tag;

  mkTestPortNames _mkTestPortNames (
   .CLK( CLK ),
   .RST_N( RST_N ),
   .RDY_results( RDY_results ),
   .EN_results( EN_results ),
   .size( { size_hi,size_lo } ),
   .type( type ),
   .RDY_result( RDY_result ),
   .result( result ),
   .RDY_args( RDY_args ),
   .args( args ),
   .args_1( args_1 ),
   .RDY_enable( RDY_enable ),
   .EN_enable( EN_enable ),
   .RDY_ready( RDY_ready ),
   .ready( ready ),
   .RDY_clock( RDY_clock ),
   .clock( clock ),
   .RDY_reset( RDY_reset ),
   .reset( reset ),
   .RDY_method( RDY_method ),
   .method( method ),
   .RDY_nan( RDY_nan ),
   .nan( not_a_number ),
   .RDY_lanes_0_swap( RDY_lanes_0_swap ),
   .EN_lanes_0_swap( EN_lanes_0_swap ),
   .lanes_0_swap_data( { first_hi,first_lo } ),
   .lanes_0_swap_tag( lanes_0_swap_tag ),
   .lanes_0_swap_1_data( { lanes_0_swap_1_data_hi,lanes_0_swap_1_data_lo } ),
   .lanes_0_swap_1_tag( lanes_0_swap_1_tag ),
   .RDY_lanes_1_swap( RDY_lanes_1_swap ),
   .EN_lanes_1_swap( EN_lanes_1_swap ),
   .lanes_1_swap_data( { lanes_1_swap_data_hi,lanes_1_swap_data_lo } ),
   .lanes_1_swap_tag( lanes_1_swap_tag ),
   .lanes_1_swap_1_data( { lanes_1_swap_1_data_hi,lanes_1_swap_1_data_lo } ),
   .lanes_1_swap_1_tag( lanes_1_swap_1_tag )
  );

endmodule
