import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson.Basic

namespace HashSigTools.Runner.Protocol

open Lean

private def hexDigit (c : Char) : Except String Nat :=
  if '0' ≤ c && c ≤ '9' then pure (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then pure (c.toNat - 'A'.toNat + 10)
  else throw s!"invalid hexadecimal character {c}"

def fromHex (input : String) : Except String (List UInt8) :=
  go input.toList []
where
  go : List Char → List UInt8 → Except String (List UInt8)
  | [], bytes => pure bytes.reverse
  | high :: low :: rest, bytes => do
    let high ← hexDigit high
    let low ← hexDigit low
    go rest ((16 * high + low).toUInt8 :: bytes)
  | _, _ => throw "odd hexadecimal string length"

def toHex (bytes : List UInt8) : String :=
  let digit := fun n : Nat ↦ Char.ofNat (if n < 10 then 48 + n else 87 + n)
  String.ofList (bytes.flatMap fun x ↦ [digit (x.toNat / 16), digit (x.toNat % 16)])

def bytes (request : Json) (name : String) : Except String (List UInt8) := do
  fromHex (← request.getObjValAs? String name)

/-- Read one request per line and flush a response. Failed requests preserve the session state. -/
def run {State : Type} (reply : State → String → Except String (Json × State)) (initial : State) :
    IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut state := initial
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let response ←
      match reply state line with
      | .ok (result, next) =>
        state := next
        pure (Json.mkObj [("ok", result)])
      | .error msg => pure (Json.mkObj [("error", toJson msg)])
    output.putStrLn response.compress
    output.flush

end HashSigTools.Runner.Protocol
