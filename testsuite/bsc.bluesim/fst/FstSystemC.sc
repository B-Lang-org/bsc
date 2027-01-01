// The argument says how the program ends: "stop" (sc_stop), "return"
// (from sc_main) or "exit" (during the simulation).
#include <systemc.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>

#include "mkFstSystemC1_systemc.h"
#include "mkFstSystemC2_systemc.h"

static const char* ending = "";

SC_MODULE(Ender)
{
  sc_in<bool> CLK;
  int edges;

  void count_edge()
  {
    if (++edges != 20)
      return;
    if (!strcmp(ending, "stop"))
      sc_stop();
    if (!strcmp(ending, "exit"))
      exit(0);
  }

  SC_CTOR(Ender) : edges(0)
  {
    SC_METHOD(count_edge);
    sensitive << CLK.pos();
    dont_initialize();
  }
};

int sc_main(int argc, char* argv[])
{
  if (argc > 1)
    ending = argv[1];

  sc_clock clk("clk", 10, SC_NS);
  sc_signal<bool> rst_n;
  mkFstSystemC1 model1("model1");
  mkFstSystemC2 model2("model2");
  Ender ender("ender");
  model1.CLK(clk);
  model1.RST_N(rst_n);
  model2.CLK(clk);
  model2.RST_N(rst_n);
  ender.CLK(clk);

  printf("simulating\n");
  rst_n.write(false);
  sc_start(2, SC_NS);
  rst_n.write(true);
  sc_start(300, SC_NS);
  return 0;
}
