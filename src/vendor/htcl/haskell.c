#include <stdio.h>
#include <stdlib.h>

#include "HsFFI.h"
#include "Rts.h"

#include "tcl.h"

// initialize the haskell runtime system
int
htcl_initHaskellRTS(int *argc, char **argv[])
{
  RtsConfig conf = defaultRtsConfig;

  conf.rts_opts_enabled = RtsOptsAll;
  // Keep these in step with RTSFLAGS in src/comp/Makefile: the profiled
  // RTS gets the profiling build's larger stack cap
  conf.rts_opts = rts_isProfiled() ? "-H256m -K256m -i1" : "-H256m -K10m -i1";
  hs_init_ghc(argc, argv, conf);

  // register haskell exit function, finish
  return atexit(hs_exit);
}

// finalizer callback for Tcl objects; we need a function pointer to this
// callback, and Tcl_DecrRefCount is a macro, so we have to write a manual
// wrapper (not even CApiFFI works for the ptr-to-fn use case)
void
htcl_finalizeTclObj(Tcl_Obj* o)
{
#ifdef TCL85
/* Workaround for https://sourceforge.net/p/tcl/bugs/4043/ */
  if (Tcl_IsShared(o) == 1)
#endif
  Tcl_DecrRefCount(o);
}
