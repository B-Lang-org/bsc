import Vector::*;

// A module with many methods, some of them named in an always_ready
// list and some in an always_enabled list, for the "ports" and
// "porttypes" subcommands (port_types.exp)

interface Slot;
   method Bit#(8) get();
   method Action put(Bit#(8) x);
   method ActionValue#(Bit#(8)) swap(Bit#(8) x);
endinterface

interface PortLists;
   interface Vector#(12, Slot) slot;
endinterface

(* synthesize,
   always_ready = "slot_0_get, slot_2_get, slot_4_get, slot_6_get, slot_8_get, slot_10_get, slot_1_put, slot_3_put, slot_5_swap",
   always_enabled = "slot_7_put, slot_9_put, slot_11_swap" *)
module mkPortLists(PortLists);
   Vector#(12, Reg#(Bit#(8))) rgs <- replicateM(mkRegU);

   function Slot mkSlot(Integer i);
      return (interface Slot;
                 method get() = rgs[i];
                 method Action put(Bit#(8) x);
                    rgs[i] <= x;
                 endmethod
                 method ActionValue#(Bit#(8)) swap(Bit#(8) x);
                    rgs[i] <= x;
                    return rgs[i];
                 endmethod
              endinterface);
   endfunction

   interface slot = genWith(mkSlot);
endmodule

(* synthesize *)
module sysPortLists();
   PortLists dut <- mkPortLists;

   // the always-enabled methods must be called on every clock
   rule drive;
      dut.slot[7].put(1);
      dut.slot[9].put(2);
      let v <- dut.slot[11].swap(3);
      $display("%h", v);
   endrule
endmodule
