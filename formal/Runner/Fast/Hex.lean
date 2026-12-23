import HashSigTools.Runner.Protocol

namespace leanXMSS.Runner.Hex

/-- All valid hex digits are single-byte UTF-8 characters. Use 255 as
a sentinel so the hot loop can validate two digits without boxing. -/
@[inline] def nibble (b : UInt8) : UInt8 :=
  if 48 ≤ b && b ≤ 57 then b - 48
  else if 97 ≤ b && b ≤ 102 then b - 87
  else if 65 ≤ b && b ≤ 70 then b - 55
  else 255

def decode (src : @& ByteArray) (i : Nat) (out : ByteArray) : Option ByteArray :=
  if h : i + 1 < src.size then
    let a := nibble src[i]
    let b := nibble src[i + 1]
    if a ≤ 15 && b ≤ 15 then
      decode src (i + 2) (out.push (16 * a + b))
    else none
  else if i = src.size then some out else none
termination_by src.size - i

/-- On malformed input the shared decoder determines the error, including
which invalid character takes precedence over an odd final digit. -/
def fromHexBuffer (s : String) : Except String ByteArray :=
  let src := s.toUTF8
  match decode src 0 (ByteArray.emptyWithCapacity (src.size / 2)) with
  | some out => .ok out
  | none => List.toByteArray <$> HashSigTools.Runner.Protocol.fromHex s

end leanXMSS.Runner.Hex
