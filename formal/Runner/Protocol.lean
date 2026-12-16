import HashSigTools.Runner.Protocol
import Scheme.Core.Concrete

namespace leanXMSS.Runner

open Lean Spec HashSigTools.Runner.Protocol

export HashSigTools.Runner.Protocol (fromHex toHex)

structure Operations (State : Type) where
  keccak : Bytes → Bytes
  shake : Bytes → Nat → Bytes
  verify : Bytes → Nat → Bytes → Bytes → Bool
  verifyTrace : Option (Bytes → Nat → Bytes → Bytes → Json) := none
  keygen : Bytes → Bytes × SecretKey
  keygenWith : Nat → Nat → Nat → Bytes → Bytes × SecretKey
  sign : State → SecretKey → Nat → Bytes → Option Bytes × State
  signBounded : State → Nat → SecretKey → Nat → Bytes → (Option Bytes × Nat) × State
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

def reply {State : Type} (ops : Operations State) (state : State) (line : String) :
    Except String (Json × State) := do
  let request ← Json.parse line
  match ← request.getObjValAs? String "op" with
  | "verify" =>
    let (pk, index, message, signature) ← verificationInput request
    pure (toJson (ops.verify pk index message signature), state)
  | "verifyTrace" =>
    let (pk, index, message, signature) ← verificationInput request
    let some trace := ops.verifyTrace | throw "trace is available in the reference runner"
    pure (trace pk index message signature, state)
  | "keccak" =>
    pure (toJson (toHex (ops.keccak (← bytes request "data"))), state)
  | "shake" =>
    let length ← request.getObjValAs? Nat "size"
    pure (toJson (toHex (ops.shake (← bytes request "data") length)), state)
  | "keygen" =>
    let seed ← bytes request "seed"
    pure (publicKey (ops.keygen seed), state)
  | "keygenReduced" =>
    let seed ← bytes request "seed"
    let height ← request.getObjValAs? Nat "height"
    unless height < H do throw "reduced keygen needs height below 32"
    pure (publicKey (ops.keygenWith (2 ^ height) height (min height CACHED) seed), state)
  | "sign" =>
    let key ← keyFromJson (← request.getObjVal? "key")
    let index ← request.getObjValAs? Nat "index"
    let message ← bytes request "message"
    let (signature, next) := ops.sign state key index message
    pure (toJson (signature.map toHex), next)
  | "signBounded" =>
    let key ← keyFromJson (← request.getObjVal? "key")
    let index ← request.getObjValAs? Nat "index"
    let message ← bytes request "message"
    let limit ← request.getObjValAs? Nat "limit"
    let ((signature, tries), next) := ops.signBounded state limit key index message
    pure (Json.mkObj [("signature", toJson (signature.map toHex)), ("tries", toJson tries)], next)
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
    pure (Json.mkObj [("found", toJson encoded), ("tries", toJson tries)], state)
  | _ => throw "unknown operation"

def run {State : Type} (initial : State) (ops : Operations State) : IO Unit :=
  HashSigTools.Runner.Protocol.run (reply ops) initial

end leanXMSS.Runner
