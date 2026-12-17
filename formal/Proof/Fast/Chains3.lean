module

public import Fast.Chains3

@[expose] public section

namespace leanXMSS.Fast.Chains3

open FastKeccak

theorem four_eq (ts : Four Packed) (xs : Four Node) :
    four ts xs = Chain18.run ts xs 0 3 := by
  rw [Chain18.run, Chain18.continue4, Chain18.continue4, Chain18.continue4]
  rfl

theorem runEight_eq (header : Packed) (indices : Eight Nat) (xs : Eight Node) (start : Nat) :
    runEight header indices xs start =
      Chain8.run (indices.map (withHeight header)) xs start (3 - start) := by
  match start with
  | 0 | 1 | 2 => rfl
  | n + 3 =>
    rw [runEight, runPacked, ite_eq_right (by omega), show 3 - (n + 3) = 0 by omega, Chain8.run]

theorem consecutiveAddresses_eq (j : Nat) :
    consecutiveAddresses j = addresses (consecutive j) := by
  unfold consecutiveAddresses
  split <;> rfl

theorem eight_eq (header : Packed) (j : Nat) (xs : Eight Node) :
    eight header j xs = Chain8.run
      ⟨Chain8.templates (withHeight header) j, Chain8.templates (withHeight header) (j + 4)⟩
      xs 0 3 := by
  rw [eight, consecutiveAddresses_eq]
  change runEight header (consecutive j) xs 0 = _
  rw [runEight_eq]
  rfl

theorem endpoints_eq (header : Packed) :
    endpoints header = Leaf8.endpoints8 (withHeight header) 3 := by
  funext j lo hi
  simp only [endpoints, four_eq, eight_eq, Leaf8.endpoints8, Chain8.batch8, Chain8.batch4]
  split <;> rfl

end leanXMSS.Fast.Chains3
