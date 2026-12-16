module

import Lean.Data.Options

register_option hashsig.eightChains : Bool := {
  defValue := false
  descr := "Process full WOTS batches with the eight-way Keccak kernel."
}
