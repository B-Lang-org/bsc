package CoherencePrint;

// The coherence annotations must survive printing (-dparsed).

typeclass incoherent Which#(type a);
   function Bit#(8) which(a x);
endtypeclass

typeclass coherent Other#(type a, type b) dependencies (a determines b);
   function b other(a x);
endtypeclass

typeclass Plain#(type a);
   function Bit#(8) plain(a x);
endtypeclass

endpackage
