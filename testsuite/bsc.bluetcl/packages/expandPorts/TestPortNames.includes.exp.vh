// autocreated by expandPorts.tcl 2.0 and portUtil.tcl 2.0

  wire   CLK;
  wire   RST_N;
  // ====================
  // Method = results
  //   ready  => RDY_results            1   Bit#(1)
  //   enable => EN_results             1   Bit#(1)
  //   result => size                   8   ActionValue#(TestPortNames::Fields)
  //   result => type                   4   ActionValue#(Bit#(4))
  wire   RDY_results;
  wire   EN_results;
  wire   [ 7 : 0 ] size;
  wire   [ 4 : 0 ] size_hi;  // size[7:3]
  wire   [ 2 : 0 ] size_lo;  // size[2:0]
  wire   [ 3 : 0 ] type;

  // ====================
  // Method = result
  //   ready  => RDY_result             1   Bit#(1)
  //   result => result                 8   Bit#(8)
  wire   RDY_result;
  wire   [ 7 : 0 ] result;

  // ====================
  // Method = args
  //   ready  => RDY_args               1   Bit#(1)
  //   result => args                   3   Bit#(3)
  //   input  => args_1                 3   Bit#(3)
  wire   RDY_args;
  wire   [ 2 : 0 ] args;
  wire   [ 2 : 0 ] args_1;

  // ====================
  // Method = enable
  //   ready  => RDY_enable             1   Bit#(1)
  //   enable => EN_enable              1   Bit#(1)
  wire   RDY_enable;
  wire   EN_enable;

  // ====================
  // Method = ready
  //   ready  => RDY_ready              1   Bit#(1)
  //   result => ready                  1   Bool
  wire   RDY_ready;
  wire   ready;

  // ====================
  // Method = clock
  //   ready  => RDY_clock              1   Bit#(1)
  //   result => clock                  2   Bit#(2)
  wire   RDY_clock;
  wire   [ 1 : 0 ] clock;

  // ====================
  // Method = reset
  //   ready  => RDY_reset              1   Bit#(1)
  //   result => reset                  3   Bit#(3)
  wire   RDY_reset;
  wire   [ 2 : 0 ] reset;

  // ====================
  // Method = method
  //   ready  => RDY_method             1   Bit#(1)
  //   result => method                 4   Bit#(4)
  wire   RDY_method;
  wire   [ 3 : 0 ] method;

  // ====================
  // Method = nan
  //   ready  => RDY_nan                1   Bit#(1)
  //   result => nan                    5   Bit#(5)
  wire   RDY_nan;
  wire   [ 4 : 0 ] nan;
  wire   [ 4 : 0 ] not_a_number;  // nan[4:0]

  // ====================
  // Method = lanes_0_swap
  //   ready  => RDY_lanes_0_swap       1   Bit#(1)
  //   enable => EN_lanes_0_swap        1   Bit#(1)
  //   result => lanes_0_swap_data      8   ActionValue#(TestPortNames::Fields)
  //   result => lanes_0_swap_tag       4   ActionValue#(Bit#(4))
  //   input  => lanes_0_swap_1_data    8   TestPortNames::Fields
  //   input  => lanes_0_swap_1_tag     4   Bit#(4)
  wire   RDY_lanes_0_swap;
  wire   EN_lanes_0_swap;
  wire   [ 7 : 0 ] lanes_0_swap_data;
  wire   [ 4 : 0 ] first_hi;  // lanes_0_swap_data[7:3]
  wire   [ 2 : 0 ] first_lo;  // lanes_0_swap_data[2:0]
  wire   [ 3 : 0 ] lanes_0_swap_tag;
  wire   [ 7 : 0 ] lanes_0_swap_1_data;
  wire   [ 4 : 0 ] lanes_0_swap_1_data_hi;
  wire   [ 2 : 0 ] lanes_0_swap_1_data_lo;
  wire   [ 3 : 0 ] lanes_0_swap_1_tag;

  // ====================
  // Method = lanes_1_swap
  //   ready  => RDY_lanes_1_swap       1   Bit#(1)
  //   enable => EN_lanes_1_swap        1   Bit#(1)
  //   result => lanes_1_swap_data      8   ActionValue#(TestPortNames::Fields)
  //   result => lanes_1_swap_tag       4   ActionValue#(Bit#(4))
  //   input  => lanes_1_swap_1_data    8   TestPortNames::Fields
  //   input  => lanes_1_swap_1_tag     4   Bit#(4)
  wire   RDY_lanes_1_swap;
  wire   EN_lanes_1_swap;
  wire   [ 7 : 0 ] lanes_1_swap_data;
  wire   [ 4 : 0 ] lanes_1_swap_data_hi;  // lanes_1_swap_data[7:3]
  wire   [ 2 : 0 ] lanes_1_swap_data_lo;  // lanes_1_swap_data[2:0]
  wire   [ 3 : 0 ] lanes_1_swap_tag;
  wire   [ 7 : 0 ] lanes_1_swap_1_data;
  wire   [ 4 : 0 ] lanes_1_swap_1_data_hi;
  wire   [ 2 : 0 ] lanes_1_swap_1_data_lo;
  wire   [ 3 : 0 ] lanes_1_swap_1_tag;


`ifndef __EXPANDPORTS_NO_RENAMES__
  assign size_hi = size[7:3];
  assign size_lo = size[2:0];
  assign not_a_number = nan[4:0];
  assign first_hi = lanes_0_swap_data[7:3];
  assign first_lo = lanes_0_swap_data[2:0];
  assign lanes_0_swap_1_data[7:3] = lanes_0_swap_1_data_hi;
  assign lanes_0_swap_1_data[2:0] = lanes_0_swap_1_data_lo;
  assign lanes_1_swap_data_hi = lanes_1_swap_data[7:3];
  assign lanes_1_swap_data_lo = lanes_1_swap_data[2:0];
  assign lanes_1_swap_1_data[7:3] = lanes_1_swap_1_data_hi;
  assign lanes_1_swap_1_data[2:0] = lanes_1_swap_1_data_lo;
`endif

`ifndef __EXPANDPORTS_DONT_CREATE_DUT__
  mkTestPortNames _mkTestPortNames (
   .CLK( CLK ),
   .RST_N( RST_N ),
   .RDY_results( RDY_results ),
   .EN_results( EN_results ),
   .size( size ),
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
   .nan( nan ),
   .RDY_lanes_0_swap( RDY_lanes_0_swap ),
   .EN_lanes_0_swap( EN_lanes_0_swap ),
   .lanes_0_swap_data( lanes_0_swap_data ),
   .lanes_0_swap_tag( lanes_0_swap_tag ),
   .lanes_0_swap_1_data( lanes_0_swap_1_data ),
   .lanes_0_swap_1_tag( lanes_0_swap_1_tag ),
   .RDY_lanes_1_swap( RDY_lanes_1_swap ),
   .EN_lanes_1_swap( EN_lanes_1_swap ),
   .lanes_1_swap_data( lanes_1_swap_data ),
   .lanes_1_swap_tag( lanes_1_swap_tag ),
   .lanes_1_swap_1_data( lanes_1_swap_1_data ),
   .lanes_1_swap_1_tag( lanes_1_swap_1_tag )
  );
`endif
