package Array;

// TODO XXX primArrayNewU could be replaced with bracket syntax
// TODO XXX this file needs more comments
// TODO XXX remove all reference to right and left, and change to 0th and Nth

import List::*;

// Element i of v.  With a fixed length and a static index the subscript is
// checked, so an index beyond the length is an error (ragged arguments of
// zipWith or concat).  With a length or an index that depends on a numeric
// size parameter the caller's loop bounds the index.
function any_T selChk(Array#(any_T) v, Integer i);
  return (isStaticInteger(arrayLength(v)) && isStaticInteger(i)) ? v[i] : primArraySelect(v, i);
endfunction


// Map starting at the Nth element
function Array#(res_T) map(function res_T f(any_T x), Array#(any_T) v);
  function res_T mkElem(Integer i) = f(primArraySelect(v, i));
  return genArr(arrayLength(v), mkElem);
endfunction

// A fold function,  starting at the Nth element
function res_T foldr(function res_T f(any_T x, res_T y), res_T start, Array#(any_T) v);

  Integer ln = arrayLength(v);
  if (!isStaticInteger(ln))
    return primArrayFoldr(f, start, v);
  else begin
    res_T temp = start;

    for(Integer i = (ln - 1); i >= 0; i = i - 1)
      temp = f(v[i], temp);

    return temp;
  end

endfunction

// A scan operation starting the Nth operation
function Array#(res_T) scanr(function res_T f(any_T x, res_T y), res_T start, Array#(any_T) v);

  Integer ln = arrayLength(v);
  if (!isStaticInteger(ln))
    return primArrayScanr(f, start, v);
  else begin
    Array#(res_T) resv = primArrayNewU(ln + 1);
    resv[ln] = start;

    for(Integer i = (ln - 1); i >= 0; i = i - 1)
      resv[i] = f(v[i], resv[i + 1]);

    return resv;
  end

endfunction

// a fold 1 function starting at Nth element
function any_T foldr1(function any_T f(any_T x, any_T y), Array#(any_T) v);

  Integer ln = arrayLength(v);
  if (!isStaticInteger(ln))
    return primArrayFoldr1(f, v);
  else begin
    any_T temp = v[ln - 1];

    for(Integer i = (ln - 2); i >= 0; i = i - 1)
      temp = f(v[i], temp);

    return temp;
  end

endfunction

// a fold function starting from 0th index
function res_T foldl(function res_T f(res_T x, any_T y), res_T start, Array#(any_T) v);

  Integer ln = arrayLength(v);
  if (!isStaticInteger(ln))
    return primArrayFoldl(f, start, v);
  else begin
    res_T temp = start;

    for(Integer i = 0; i < ln; i = i + 1)
      temp = f(temp, v[i]);

    return temp;
  end

endfunction


// a fold function starting from 0th index
function any_T fold(function any_T f(any_T x, any_T y), Array#(any_T) v);

  Integer ln = arrayLength(v);

  // The reduction below pairs neighbours level by level.  That tree has no
  // form yet for a length that is a numeric size parameter, and a chain in
  // its place gives another value for a function that is not associative.
  if (!isStaticInteger(ln))
    return primGenerateError(129, getStringPosition("fold"),
                             "The function fold (a reduction as a balanced tree) is not supported for a Vector whose length is a numeric size parameter of a synthesized module.  Use foldl1 or foldr1, which reduce in a stated order, or a fixed-length Vector.");
  else if(ln == 0)
     return error("Vector.Fold: Zero length Vector");
  else if (ln == 1)
    return (v[0]);
  else
    begin

      Integer nln = div(ln+1,2);

      Array#(any_T) temp = primArrayNewU(nln);

      for(Integer i = 0; i < div(ln,2); i = i + 1)
        temp[i] = f(v[2*i], v[2*i+1]);
      if (nln != div(ln,2))
        temp[nln-1] = v[ln-1];
      return fold(f, temp);
    end

endfunction


// a fold 1 functions, starting at
function any_T foldl1(function any_T f(any_T x, any_T y), Array#(any_T) v);

  Integer ln = arrayLength(v);
  if (!isStaticInteger(ln))
    return primArrayFoldl1(f, v);
  else begin
    any_T temp = v[0];

    for(Integer i = 1; i < ln; i = i + 1)
      temp = f(temp, v[i]);

    return temp;
  end

endfunction

// a scan 1 from the 0th element
function Array#(res_T) scanl(function res_T f(res_T x, any_T y), res_T start, Array#(any_T) v);

  Integer vln = arrayLength(v);
  if (!isStaticInteger(vln))
    return primArrayScanl(f, start, v);
  else begin
    Integer ln = vln + 1;
    Array#(res_T) resv = primArrayNewU(ln);
    resv[0] = start;

    for(Integer i = 1; i < ln; i = i + 1)
      resv[i] = f(resv[i - 1], v[i - 1]);

    return resv;
  end

endfunction

// Pack
function Bit#(vsz) packArray(Array#(any_T) v)
  provisos
         (Bits#(any_T, sz));
   Integer vszI = valueOf(vsz);
   Integer szI  = valueOf(sz);
   if (isStaticInteger(vszI) && (vszI == 0)) begin
     if (isStaticInteger(szI) && (szI == 0))
       return 0;
     else if (isStaticInteger(arrayLength(v)) && (arrayLength(v) == 0))
       return 0;
     else if (isStaticInteger(szI) && isStaticInteger(arrayLength(v)))
       return error ("Zero result vector when non-zero size expected!");
     else
       return primArrayPack(map(pack, v));
   end
   else if (isStaticInteger(szI) && (szI == 0))
     return 0;
   else begin
     Integer inferLength = div(vszI, szI);
     if (!isStaticInteger(inferLength))
       return primArrayPack(map(pack, v));
     else begin
       function Bit#(m) flatN(Integer n, Array#(Bit#(k)) b);
         if (n == inferLength)
           return 0;
         else
           return (flatN(n+1, b) << (valueOf(k))) | b[n][(valueOf(k) - 1):0];
       endfunction
       if (inferLength > 0) begin
         Array#(Bit#(sz)) packedArray = primArrayNewU(inferLength);
         for(Integer i = inferLength - 1; i >= 0; i = i - 1)
           packedArray[i] = pack(v[i]);
         return flatN(0, packedArray);
       end
       else
         return error ("Result vector too short for pack!");
     end
   end
endfunction

// Unpack
function Array#(any_T) unpackArray(Bit#(n) bts, Integer ln)
  provisos
          (Bits#(any_T, sz));
  Integer k = valueOf(sz);
  function any_T mkElem(Integer i);
    if (isStaticInteger(k) && (k == 0))
      return unpack(0);
    else begin
      Bit#(sz) v = bts[((i*k)+k-1):(i*k)];
      return unpack(v);
    end
  endfunction
  return genArr(ln, mkElem);
endfunction


function Array#(any_T) takeAt(Array#(any_T) v, Integer hi, Integer lo);
  Integer ln = hi - lo + 1;
  if (!isStaticInteger(ln)) begin
    function any_T mkElem(Integer x) = selChk(v, x + lo);
    return primArrayGen(ln, mkElem);
  end
  else if (ln > 0) begin
    Array#(any_T) resv = primArrayNewU(ln);
    for (Integer x = 0; x < ln; x = x + 1)
      resv[x] = v[x + lo];
    return resv;
  end
  else return primArrayNewU(0);
endfunction


function Array#(any_T) genWith(Integer n, function any_T initfun(Integer k));
  Array#(any_T) arr = primArrayNewU(n);
  for (Integer x = (n - 1); x >= 0; x = x - 1)
    arr[x] = initfun(x);
  return arr;
endfunction

function Array#(any_T) genArr(Integer n, function any_T initfun(Integer k));
  if (!isStaticInteger(n)) return primArrayGen(n, initfun);
  else return genWith(n, initfun);
endfunction


//implicitly reverse list
function List#(any_T) arrayToList(Array#(any_T) v);

   List#(any_T) res = Nil;

   Integer ln = arrayLength(v);

   for (Integer x = (ln - 1); x >= 0; x = x - 1)
     res = cons(v[x], res);

   return res;

endfunction

//implicitly reverse list
function Array#(any_T) listToArray(List#(any_T) l);

   Integer ln = length(l);
   Array#(any_T) res = primArrayNewU(ln);

   for (Integer x = 0; x < ln; x = x + 1)
   begin
     res[x] = head(l);
     l = tail(l);
   end

   return res;

endfunction


function Array#(any_T) append(Array#(any_T) v1, Array#(any_T) v2);
   Integer ln1 = arrayLength(v1);
   Integer ln2 = arrayLength(v2);
   function any_T mkElem(Integer x) = (x < ln2) ? primArraySelect(v2, x) : primArraySelect(v1, x - ln2);
   return genArr(ln1 + ln2, mkElem);
endfunction


function Array#(any_T) concat(Array#(Array#(any_T)) v);
   Integer ln1 = arrayLength(v);
   if (isStaticInteger(ln1) && (ln1 == 0))
     return primArrayNewU(0);
   else begin
     Integer ln2 = arrayLength(v[0]);
     function any_T mkElem(Integer k) = selChk(selChk(v, div(k, ln2)), mod(k, ln2));
     return genArr(ln1 * ln2, mkElem);
   end
endfunction


// [A,B,C] => [A,B,C, _]
function Array#(any_T) growRight(Array#(any_T) v, Integer k);

   Integer ln = arrayLength(v);
   Array#(any_T) vnew = primArrayNewU(k);

   return append(v, vnew);

endfunction


// [A,B,C] => [_, A,B,C]
function Array#(any_T) growLeft(Array#(any_T) v, Integer k);

   Integer ln = arrayLength(v);
   Array#(any_T) vnew = primArrayNewU(k);

   return append(vnew, v);

endfunction


// [A,B,C] => [A,B]
function Array#(any_T) shrinkRight(Array#(any_T) v, Integer k);

   Integer ln = arrayLength(v);
   return takeAt(v, ln - 1, k);

endfunction

// [A,B,C] => [B, C]
function Array#(any_T) shrinkLeft(Array#(any_T) v, Integer k);

   Integer ln = arrayLength(v);
   return takeAt(v, ln - k - 1, 0);

endfunction


// zip functions
function Array#(Tuple2#(fst_T, snd_T)) zip(Array#(fst_T) v1, Array#(snd_T) v2);
  return zipWith(tuple2, v1, v2);
endfunction

function Array#(Tuple3#(fst_T, snd_T, thd_T)) zip3(Array#(fst_T) v1, Array#(snd_T) v2, Array#(thd_T) v3);
  return zipWith3(tuple3, v1, v2, v3);
endfunction

function Array#(Tuple4#(fst_T, snd_T, thd_T, fth_T)) zip4(Array#(fst_T) v1, Array#(snd_T) v2, Array#(thd_T) v3, Array#(fth_T) v4);
  function Tuple4#(fst_T, snd_T, thd_T, fth_T) mkElem(Integer i) =
    tuple4(selChk(v1, i), selChk(v2, i), selChk(v3, i), selChk(v4, i));
  return genArr(arrayLength(v1), mkElem);
endfunction

// unzip
function Tuple2#(Array#(fst_T), Array#(snd_T)) unzip(Array#(Tuple2#(fst_T, snd_T)) v);
  function fst_T f1(Tuple2#(fst_T, snd_T) p) = p.fst;
  function snd_T f2(Tuple2#(fst_T, snd_T) p) = p.snd;
  return tuple2(map(f1, v), map(f2, v));
endfunction

// zip with
function Array#(res_T) zipWith(function res_T f(fst_T f, snd_T s), Array#(fst_T) v1, Array#(snd_T) v2);
  function res_T mkElem(Integer i) = f(selChk(v1, i), selChk(v2, i));
  return genArr(arrayLength(v1), mkElem);
endfunction

// zip with 3
function Array#(res_T) zipWith3(function res_T f(fst_T f, snd_T s, thd_T t), Array#(fst_T) v1, Array#(snd_T) v2, Array#(thd_T) v3);
  function res_T mkElem(Integer i) = f(selChk(v1, i), selChk(v2, i), selChk(v3, i));
  return genArr(arrayLength(v1), mkElem);
endfunction

function Array#(any_T) reverse(Array#(any_T) v);
  Integer ln = arrayLength(v);
  if (isStaticInteger(ln) && (ln <= 1))
    return v;
  else begin
    function any_T mkElem(Integer i) = primArraySelect(v, ln - 1 - i);
    return genArr(ln, mkElem);
  end
endfunction

function Bool elem(any_T x, Array#(any_T) v)
  provisos
          (Eq#(any_T));
  function Bool eqX(any_T y) = (x == y);
  return any(eqX, v);
endfunction

function Bool any(function Bool f(any_T x), Array#(any_T) v);
  Integer ln = arrayLength(v);
  if (!isStaticInteger(ln)) begin
    function Bool step(Bool acc, any_T x) = acc || f(x);
    return primArrayFoldl(step, False, v);
  end
  else begin
    Bool res = False;
    for(Integer i = 0; (i < ln) && (res == False); i = i + 1)
      res = f(v[i]);
    return res;
  end
endfunction

function Bool all(function Bool f(any_T x), Array#(any_T) v);
  Integer ln = arrayLength(v);
  if (!isStaticInteger(ln)) begin
    function Bool step(Bool acc, any_T x) = acc && f(x);
    return primArrayFoldl(step, True, v);
  end
  else begin
    Bool res = True;
    for(Integer i = 0; (i < ln) && (res == True); i = i + 1)
      res = f(v[i]);
    return res;
  end
endfunction

endpackage
