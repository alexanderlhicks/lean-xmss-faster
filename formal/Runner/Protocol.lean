import HashSigTools.Runner.Protocol
import Scheme.Core.Concrete

namespace leanXMSS.Runner

open Lean Spec HashSigTools.Runner.Protocol

export HashSigTools.Runner.Protocol (fromHex toHex)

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

def run (ops : Operations) : IO Unit :=
  HashSigTools.Runner.Protocol.run (fun () line ↦ (·, ()) <$> reply ops line) ()

end leanXMSS.Runner
