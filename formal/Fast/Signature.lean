module

public import Fast.Wots

@[expose] public section

namespace leanXMSS.Fast.Signature

open Spec

/-- Test the exact size without traversing an oversized suffix. Most
iterations only inspect the list constructors of one eight-byte group. -/
def hasBytes (n : Nat) (xs : @& Bytes) : Bool :=
  match xs with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    if n < 8 then false else hasBytes (n - 8) rest
  | tail => decide (tail.length = n)

@[inline] def word (a b c d e f g h : UInt8) : UInt64 :=
  a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) ||| (d.toUInt64 <<< 24) |||
  (e.toUInt64 <<< 32) ||| (f.toUInt64 <<< 40) ||| (g.toUInt64 <<< 48) ||| (h.toUInt64 <<< 56)

@[inline] def node (a b c d e f g h i j k l m n o p q r s t : UInt8) : Node :=
  ⟨word a b c d e f g h, word i j k l m n o p,
    q.toUInt64 ||| (r.toUInt64 <<< 8) ||| (s.toUInt64 <<< 16) ||| (t.toUInt64 <<< 24)⟩

/-- Return the unconsumed suffix so the path starts where the WOTS reader stopped. -/
def fromList (count : Nat) (xs : @& Bytes) : List Node × Bytes :=
  match count with
  | 0 => ([], xs)
  | count + 1 =>
    match xs with
    | a :: b :: c :: d :: e :: f :: g :: h :: i :: j ::
      k :: l :: m :: n :: o :: p :: q :: r :: s :: t :: rest =>
      let (nodes, tail) := fromList count rest
      (node a b c d e f g h i j k l m n o p q r s t :: nodes, tail)
    | _ => (readNodes (count + 1) xs, xs.drop ((count + 1) * N))

def listBody (sig : Bytes) : List Node × List Node :=
  let (values, path) := fromList V (sig.drop (4 + N))
  (values, (fromList H path).1)

def slice (sig : ByteArray) (off len : Nat) : Bytes :=
  (sig.extract off (off + len)).data.toList

/-- One bounds check per full node. Preserve the list reader's zero padding on short inputs. -/
def atOffset (sig : @& ByteArray) (off : Nat) : Node :=
  if h : off + 20 ≤ sig.size then
    let b := fun i : Fin 20 ↦ sig[off + i.val]'(by omega)
    node (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9)
      (b 10) (b 11) (b 12) (b 13) (b 14) (b 15) (b 16) (b 17) (b 18) (b 19)
  else readChainValue (slice sig off N)

def fromBuffer (sig : ByteArray) : Nat → Nat → List Node
  | 0, _ => []
  | count + 1, off => atOffset sig off :: fromBuffer sig count (off + N)

def bufferBody (sig : ByteArray) : List Node × List Node :=
  (fromBuffer sig V (4 + N), fromBuffer sig H (4 + N + V * N))

end leanXMSS.Fast.Signature
