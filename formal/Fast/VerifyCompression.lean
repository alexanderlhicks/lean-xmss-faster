module

public import Fast.Compression

@[expose] public section

namespace leanXMSS.Fast.VerifyCompression

open Spec FastKeccak

/-- Two 20-byte endpoints produce five complete lanes after the previous
two bytes, with two more bytes to carry into the next pair. -/
structure Pair where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  carry : UInt64

@[inline] def join (prev w : UInt64) : UInt64 :=
  (prev &&& (0xFFFF : UInt64)) ||| (w <<< 16)

@[inline] def pair (carry : UInt64) (x y : Node) : Pair :=
  let w2 := (x.hi &&& (0xFFFFFFFF : UInt64)) ||| (y.lo <<< 32)
  let w3 := (y.lo >>> 32) ||| (y.mid <<< 32)
  let w4 := (y.mid >>> 32) ||| (y.hi <<< 32)
  ⟨join carry x.lo, join (x.lo >>> 48) x.mid, join (x.mid >>> 48) w2,
   join (w2 >>> 48) w3, join (w3 >>> 48) w4, w4 >>> 48⟩

@[inline] def absorb (s : Packed) (a b c d e f g h i j k l m n o p q : UInt64) : Packed :=
  permute (xorRate s ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,0,0,0,0,0,0,0,0⟩)

set_option maxRecDepth 8192 in
/-- Five full header words plus 40 pairs give 205 words. Twelve rate
blocks consume 204. The last word and two bytes go to the common padder.
The fixed layout is checked against Compression.digest in Proof.Fast.VerifyCompression. -/
def digest (header : Bytes) (nodes : @& List Node) : Keccak.Digest256 :=
  if header.length = 42 then
    match nodes with
    | v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 ::
      v10 :: v11 :: v12 :: v13 :: v14 :: v15 :: v16 :: v17 :: v18 :: v19 ::
      v20 :: v21 :: v22 :: v23 :: v24 :: v25 :: v26 :: v27 :: v28 :: v29 ::
      v30 :: v31 :: v32 :: v33 :: v34 :: v35 :: v36 :: v37 :: v38 :: v39 ::
      v40 :: v41 :: v42 :: v43 :: v44 :: v45 :: v46 :: v47 :: v48 :: v49 ::
      v50 :: v51 :: v52 :: v53 :: v54 :: v55 :: v56 :: v57 :: v58 :: v59 ::
      v60 :: v61 :: v62 :: v63 :: v64 :: v65 :: v66 :: v67 :: v68 :: v69 ::
      v70 :: v71 :: v72 :: v73 :: v74 :: v75 :: v76 :: v77 :: v78 :: v79 :: [] =>
      let (h0, rest) := popWord header
      let (h1, rest) := popWord rest
      let (h2, rest) := popWord rest
      let (h3, rest) := popWord rest
      let (h4, _) := popWord rest
      let s := pack (Vector.replicate 25 0)
      let p0 := pair (Compression.headerCarry header) v0 v1
      let p1 := pair p0.carry v2 v3
      let p2 := pair p1.carry v4 v5
      let s := absorb s h0 h1 h2 h3 h4 p0.a p0.b p0.c
        p0.d p0.e p1.a p1.b p1.c p1.d p1.e p2.a p2.b
      let p3 := pair p2.carry v6 v7
      let p4 := pair p3.carry v8 v9
      let p5 := pair p4.carry v10 v11
      let s := absorb s p2.c p2.d p2.e p3.a p3.b p3.c p3.d p3.e
        p4.a p4.b p4.c p4.d p4.e p5.a p5.b p5.c p5.d
      let p6 := pair p5.carry v12 v13
      let p7 := pair p6.carry v14 v15
      let p8 := pair p7.carry v16 v17
      let p9 := pair p8.carry v18 v19
      let s := absorb s p5.e p6.a p6.b p6.c p6.d p6.e p7.a p7.b
        p7.c p7.d p7.e p8.a p8.b p8.c p8.d p8.e p9.a
      let p10 := pair p9.carry v20 v21
      let p11 := pair p10.carry v22 v23
      let p12 := pair p11.carry v24 v25
      let s := absorb s p9.b p9.c p9.d p9.e p10.a p10.b p10.c p10.d
        p10.e p11.a p11.b p11.c p11.d p11.e p12.a p12.b p12.c
      let p13 := pair p12.carry v26 v27
      let p14 := pair p13.carry v28 v29
      let p15 := pair p14.carry v30 v31
      let s := absorb s p12.d p12.e p13.a p13.b p13.c p13.d p13.e p14.a
        p14.b p14.c p14.d p14.e p15.a p15.b p15.c p15.d p15.e
      let p16 := pair p15.carry v32 v33
      let p17 := pair p16.carry v34 v35
      let p18 := pair p17.carry v36 v37
      let p19 := pair p18.carry v38 v39
      let s := absorb s p16.a p16.b p16.c p16.d p16.e p17.a p17.b p17.c
        p17.d p17.e p18.a p18.b p18.c p18.d p18.e p19.a p19.b
      let p20 := pair p19.carry v40 v41
      let p21 := pair p20.carry v42 v43
      let p22 := pair p21.carry v44 v45
      let s := absorb s p19.c p19.d p19.e p20.a p20.b p20.c p20.d p20.e
        p21.a p21.b p21.c p21.d p21.e p22.a p22.b p22.c p22.d
      let p23 := pair p22.carry v46 v47
      let p24 := pair p23.carry v48 v49
      let p25 := pair p24.carry v50 v51
      let p26 := pair p25.carry v52 v53
      let s := absorb s p22.e p23.a p23.b p23.c p23.d p23.e p24.a p24.b
        p24.c p24.d p24.e p25.a p25.b p25.c p25.d p25.e p26.a
      let p27 := pair p26.carry v54 v55
      let p28 := pair p27.carry v56 v57
      let p29 := pair p28.carry v58 v59
      let s := absorb s p26.b p26.c p26.d p26.e p27.a p27.b p27.c p27.d
        p27.e p28.a p28.b p28.c p28.d p28.e p29.a p29.b p29.c
      let p30 := pair p29.carry v60 v61
      let p31 := pair p30.carry v62 v63
      let p32 := pair p31.carry v64 v65
      let s := absorb s p29.d p29.e p30.a p30.b p30.c p30.d p30.e p31.a
        p31.b p31.c p31.d p31.e p32.a p32.b p32.c p32.d p32.e
      let p33 := pair p32.carry v66 v67
      let p34 := pair p33.carry v68 v69
      let p35 := pair p34.carry v70 v71
      let p36 := pair p35.carry v72 v73
      let s := absorb s p33.a p33.b p33.c p33.d p33.e p34.a p34.b p34.c
        p34.d p34.e p35.a p35.b p35.c p35.d p35.e p36.a p36.b
      let p37 := pair p36.carry v74 v75
      let p38 := pair p37.carry v76 v77
      let p39 := pair p38.carry v78 v79
      let s := absorb s p36.c p36.d p36.e p37.a p37.b p37.c p37.d p37.e
        p38.a p38.b p38.c p38.d p38.e p39.a p39.b p39.c p39.d
      packedDigest (Compression.finishTail s [p39.e] p39.carry)
    | _ => Compression.digest header nodes
  else Compression.digest header nodes

def leaf (P : Bytes) (e : Nat) (nodes : List Node) : Node :=
  let d := digest (P ++ adrs WOTS_PK e) nodes
  ⟨d[0], d[1], d[2] &&& 0xFFFFFFFF⟩

end leanXMSS.Fast.VerifyCompression
