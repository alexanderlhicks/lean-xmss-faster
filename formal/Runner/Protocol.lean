import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson.Basic
import Scheme.Core.Concrete

namespace leanXMSS.Runner

open Lean Spec

structure Operations where
  keccak : Bytes → Bytes
  shake : Bytes → Nat → Bytes
  verify : Bytes → Nat → Bytes → Bytes → Bool
  verifyTrace : Option (Bytes → Nat → Bytes → Bytes → Json) := none
  keygen : Bytes → Bytes × SecretKey
  keygenWith : Nat → Nat → Nat → Bytes → Bytes × SecretKey
  sign : SecretKey → Nat → Bytes → Option Bytes
  signBounded : Nat → SecretKey → Nat → Bytes → Option Bytes × Nat
  randomizerTries : Bytes → Bytes → Nat → Bytes → Nat → Nat → Nat → Option (Bytes × List Nat) × Nat

private def hexDigit (c : Char) : Except String Nat :=
  if '0' ≤ c && c ≤ '9' then pure (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then pure (c.toNat - 'A'.toNat + 10)
  else throw s!"invalid hexadecimal character {c}"

def fromHex (input : String) : Except String Bytes :=
  go input.toList []
where
  go : List Char → Bytes → Except String Bytes
  | [], bytes => pure bytes.reverse
  | high :: low :: rest, bytes => do
    let high ← hexDigit high
    let low ← hexDigit low
    go rest ((16 * high + low).toUInt8 :: bytes)
  | _, _ => throw "odd hexadecimal string length"

def toHex (bytes : Bytes) : String :=
  let digit := fun n : Nat ↦ Char.ofNat (if n < 10 then 48 + n else 87 + n)
  String.ofList (bytes.flatMap fun x ↦ [digit (x.toNat / 16), digit (x.toNat % 16)])

private def bytes (request : Json) (name : String) : Except String Bytes := do
  fromHex (← request.getObjValAs? String name)

def verificationInput (request : Json) : Except String (Bytes × Nat × Bytes × Bytes) := do
  let pk ← bytes request "pk"
  let index ← request.getObjValAs? Nat "index"
  let message ← bytes request "message"
  let signature ← bytes request "signature"
  pure (pk, index, message, signature)

private def keyFromJson (key : Json) : Except String SecretKey := do
  let seed ← bytes key "seed"
  let P ← bytes key "P"
  let prf ← bytes key "prf"
  let root ← bytes key "root"
  let upper ← (← key.getObjValAs? (List (List String)) "upper").mapM (·.mapM fromHex)
  pure ⟨seed, P, prf, root, upper⟩

private def publicKey (result : Bytes × SecretKey) : Json :=
  let (pk, sk) := result
  Json.mkObj [("pk", toJson (toHex pk)), ("key", Json.mkObj [
    ("seed", toJson (toHex sk.S)), ("P", toJson (toHex sk.P)),
    ("prf", toJson (toHex sk.prf)), ("root", toJson (toHex sk.root)),
    ("upper", toJson (sk.upper.map (·.map toHex)))])]

def reply (ops : Operations) (line : String) : Except String Json := do
  let request ← Json.parse line
  match ← request.getObjValAs? String "op" with
  | "verify" =>
    let (pk, index, message, signature) ← verificationInput request
    pure (toJson (ops.verify pk index message signature))
  | "verifyTrace" =>
    let (pk, index, message, signature) ← verificationInput request
    let some trace := ops.verifyTrace | throw "trace is available in the reference runner"
    pure (trace pk index message signature)
  | "keccak" =>
    pure (toJson (toHex (ops.keccak (← bytes request "data"))))
  | "shake" =>
    let length ← request.getObjValAs? Nat "size"
    pure (toJson (toHex (ops.shake (← bytes request "data") length)))
  | "keygen" =>
    let seed ← bytes request "seed"
    pure (publicKey (ops.keygen seed))
  | "keygenReduced" =>
    let seed ← bytes request "seed"
    let height ← request.getObjValAs? Nat "height"
    unless height < H do throw "reduced keygen needs height below 32"
    pure (publicKey (ops.keygenWith (2 ^ height) height (min height CACHED) seed))
  | "sign" =>
    let key ← keyFromJson (← request.getObjVal? "key")
    let index ← request.getObjValAs? Nat "index"
    let message ← bytes request "message"
    pure (toJson ((ops.sign key index message).map toHex))
  | "signBounded" =>
    let key ← keyFromJson (← request.getObjVal? "key")
    let index ← request.getObjValAs? Nat "index"
    let message ← bytes request "message"
    let limit ← request.getObjValAs? Nat "limit"
    let (signature, tries) := ops.signBounded limit key index message
    pure (Json.mkObj [("signature", toJson (signature.map toHex)), ("tries", toJson tries)])
  | "randomizerTries" =>
    let P ← bytes request "P"
    let root ← bytes request "root"
    let index ← request.getObjValAs? Nat "index"
    let message ← bytes request "message"
    let base ← bytes request "base"
    let limit ← request.getObjValAs? Nat "limit"
    let start ← request.getObjValAs? Nat "start"
    let (found, tries) := ops.randomizerTries P root index message (toNat base) limit start
    let encoded := found.map fun (R, ds) ↦
      Json.mkObj [("randomizer", toJson (toHex R)), ("digits", toJson ds)]
    pure (Json.mkObj [("found", toJson encoded), ("tries", toJson tries)])
  | _ => throw "unknown operation"

/-- Read one request per line and flush one response per request. -/
def run (ops : Operations) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let response := match reply ops line with
      | .ok result => Json.mkObj [("ok", result)]
      | .error msg => Json.mkObj [("error", toJson msg)]
    output.putStrLn response.compress
    output.flush

end leanXMSS.Runner
