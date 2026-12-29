#include <iostream>
#include <iomanip>
#include <systemc.h>

#include "mkScSplit_systemc.h"

SC_MODULE(mkMain)
{
  sc_out<bool> CLK;
  sc_out<bool> RST_N;

  SC_CTOR(mkMain)
    : CLK("CLK"), RST_N("RST_N")
  {
    CLK.initialize(false);
    SC_THREAD(gen_clock);

    RST_N.initialize(true);
    SC_THREAD(gen_reset);
  }

  void gen_clock()
  {
    wait(1, SC_NS);
    CLK.write(true);
    wait(4, SC_NS);
    while (true)
    {
      CLK.write(false);
      wait(5, SC_NS);
      CLK.write(true);
      wait(5, SC_NS);
    }
  }

  void gen_reset()
  {
    RST_N.write(false);
    wait(2, SC_NS);
    RST_N.write(true);
  }
};

SC_MODULE(mkTb)
{
  sc_in<bool>       CLK;
  sc_out<sc_bv<8> > put_data;
  sc_in<sc_bv<8> >  get_data;
  sc_in<bool>       get_flag;
  sc_in<sc_bv<8> >  av_data;

  SC_CTOR(mkTb)
    : CLK("CLK"), put_data("put_data"), get_data("get_data"),
      get_flag("get_flag"), av_data("av_data")
  {
    put_data.initialize(sc_bv<8>(0x55));
    SC_THREAD(run_tb);
  }

  void run_tb()
  {
    wait(CLK->negedge_event());
    std::cout << "cycle 0: data=" << std::hex << std::setw(2) << std::setfill('0')
              << get_data->read().to_uint()
              << " flag=" << (get_flag->read() ? 1 : 0)
              << std::endl;

    put_data.write(sc_bv<8>(0x55));
    wait(CLK->negedge_event());
    std::cout << "cycle 1: data=" << std::hex << std::setw(2) << std::setfill('0')
              << get_data->read().to_uint()
              << " flag=" << (get_flag->read() ? 1 : 0)
              << " av=" << std::setw(2) << av_data->read().to_uint()
              << std::endl;

    put_data.write(sc_bv<8>(0x99));
    wait(CLK->negedge_event());
    std::cout << "cycle 2: data=" << std::hex << std::setw(2) << std::setfill('0')
              << get_data->read().to_uint()
              << " flag=" << (get_flag->read() ? 1 : 0)
              << " av=" << std::setw(2) << av_data->read().to_uint()
              << std::endl;

    sc_stop();
  }
};

int sc_main(int argc, char* argv[])
{
  mkMain top("top");
  mkTb tb("tb");
  mkScSplit dut("dut");

  sc_signal<bool>      clk;
  sc_signal<bool>      rstn;
  sc_signal<sc_bv<8> > put_data;
  sc_signal<sc_bv<8> > get_data;
  sc_signal<bool>      get_flag;
  sc_signal<sc_bv<8> > av_data;

  top.CLK(clk);
  top.RST_N(rstn);

  tb.CLK(clk);
  tb.put_data(put_data);
  tb.get_data(get_data);
  tb.get_flag(get_flag);
  tb.av_data(av_data);

  dut.CLK(clk);
  dut.RST_N(rstn);
  dut.putAddrData_req_data(put_data);
  dut.getAddrData_data(get_data);
  dut.getAddrFlag_flag(get_flag);
  dut.avAddrData_data(av_data);

  sc_start();
  return 0;
}
