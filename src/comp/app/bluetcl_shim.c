/*
 * tclAppInit.c --
 *
 *        Provides a default version of the main program and Tcl_AppInit
 *        procedure for Tcl applications (without Tk).
 *
 * Copyright (c) 1993 The Regents of the University of California.
 * Copyright (c) 1994-1997 Sun Microsystems, Inc.
 * Copyright (c) 1998-1999 by Scriptics Corporation.
 *
 * See the file "license.terms" for information on usage and redistribution
 * of this file, and for a DISCLAIMER OF ALL WARRANTIES.
 *
 * RCS: @(#) $Id: tclAppInit.c,v 1.11 2002/05/31 22:20:22 dgp Exp $
 */

/*
 * bluetcl's Tcl side. The program's main is Haskell (app/BluetclMain.hs), so
 * the RTS is running by the time run_bluetcl() below hands control to Tcl.
 */

#include "HsFFI.h"
#include "Rts.h"

#include "tcl.h"
#include "stdlib.h"

extern char *TclSetPreInitScript (char *string);

// The export from Haskell (app/BluetclMain.hs):
//   foreign export ccall "blueshell_Init_Foreign" blueshell_Init :: TclInterp -> IO Int
// GHC compiles this file before it generates the stub header, so the
// declaration is repeated here, with the types the stub gives it.
extern HsInt blueshell_Init_Foreign(HsPtr interp);

int bluetcl_AppInit(Tcl_Interp *interp);
int Bluespec_Init(Tcl_Interp *interp);

/*
 *----------------------------------------------------------------------
 *
 * run_bluetcl --
 *
 *        Hands control to Tcl. Called from the Haskell main once the RTS
 *        is running, which is what main did here after starting it.
 *
 * Results:
 *        None: Tcl_Main never returns here, so this procedure never
 *        returns either.
 *
 * Side effects:
 *        Whatever the application does.
 *
 *----------------------------------------------------------------------
 */

void
run_bluetcl(void)
{
  int argc;
  char **argv;

  // The arguments as the process received them, less the RTS's own options:
  // what main passed to Tcl_Main when it was C. Tcl finds the executable
  // from argv[0], and the rest must reach it byte for byte.
  getProgArgv(&argc, &argv);

  // Tcl_Main leaves through exit() and never returns to the Haskell main, so
  // the RTS is shut down from here: that flushes the Haskell stdout and
  // stderr and writes any RTS report. Under the threaded RTS hs_exit() would
  // wait for the foreign call this runs inside, which never returns, so
  // hs_exit_nowait() is used where it exists (GHC 8.2 and later).
#if __GLASGOW_HASKELL__ >= 802
  atexit(hs_exit_nowait);
#else
  atexit(hs_exit);
#endif

  Tcl_Main(argc, argv, bluetcl_AppInit);
}

/*
 *----------------------------------------------------------------------
 *
 * Tcl_AppInit --
 *
 *        This procedure performs application-specific initialization.
 *        Most applications, especially those that incorporate additional
 *        packages, will have their own version of this procedure.
 *
 * Results:
 *        Returns a standard Tcl completion code, and leaves an error
 *        message in the interp's result if an error occurs.
 *
 * Side effects:
 *        Depends on the startup script.
 *
 *----------------------------------------------------------------------
 */

// Source the Bluetcl init script
char startBS[] = "source $env(BLUESPECDIR)/tcllib/bluespec/bluespec.tcl ;";

char userStartFile[] = "~/.bluetclrc";


/* Bluespec Shell initialization
  0. The tcl interpreter is already started.
  1. No setup of path or tcl_library needed before loading standard tcl files
  2. Load the standard tcl libraries (under Tcl_Init)
  3. Load the Bluetcl package (Bluespec_Init, also names the user rc file to load)
  4. Source the startBS script from the library
     (will add the Bluespec tcllib to the tcl search path and
      will source the user's rc file)
 */

int
bluetcl_AppInit(Tcl_Interp *interp)
{

  // TCL library must be loaded from $BLUESPECDIR, so setup the right tcllibrary path here
  char *bsdir = getenv("BLUESPECDIR");
  if ( bsdir == 0 ) {
    fprintf(stderr,"BLUESPECDIR is not set.\n" );
    exit(-1);
  }

  // Run the tcl init scripts
  // This will, among other things, initialize auto_path with TCLLIBPATH
  // from the user's environment, but only if auto_path has not yet been
  // assigned
  //
  if (Tcl_Init(interp) != TCL_OK) {
    fprintf(stderr,"Unable to start tcl -- %s\n", Tcl_GetStringResult(interp));
    exit (-1);
  }

  // Initialize the Bluespec package
  if (Bluespec_Init (interp) != TCL_OK) {
    fprintf(stderr,"Unable to initialize Bluespec extensions -- %s\n", Tcl_GetStringResult(interp));
    exit (-1);
  }
  Tcl_StaticPackage( interp, "Bluetcl", Bluespec_Init, Bluespec_Init);

  // Finish the Bluespec initialization
  if (Tcl_Eval(interp, startBS) != TCL_OK) {
    fprintf(stderr,"Trouble starting bluetcl -- %s\n", Tcl_GetStringResult(interp));
    exit(-1);
  }

  return TCL_OK;
}

int Bluespec_Init(Tcl_Interp *interp)
{
  int stat = TCL_ERROR ;
  stat = (int) blueshell_Init_Foreign ( interp ) ;

  // Specific user startup file when ever starting a new interp.
  Tcl_SetVar(interp, "tcl_rcFileName", userStartFile, TCL_GLOBAL_ONLY);

  if ( stat == TCL_OK )
    stat = Tcl_PkgProvide(interp, "Bluetcl", "1.0");

  return stat ;
}
