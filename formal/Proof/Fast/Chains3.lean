module

public import Fast.Chains3

@[expose] public section

namespace leanXMSS.Fast.Chains3

open FastKeccak

theorem four_eq (ts : Four Packed) (xs : Four Node) :
    four ts xs = Chain18.run ts xs 0 3 := by
  rw [Chain18.run, Chain18.continue4, Chain18.continue4, Chain18.continue4]
  rfl

theorem eight_eq (header : Packed) (j : Nat) (xs : Eight Node) :
    eight header j xs = Chain8.run
      ⟨Chain8.templates (withHeight header) j, Chain8.templates (withHeight header) (j + 4)⟩
      xs 0 3 := by
  rw [Chain8.run, Chain8.continue8, Chain8.continue8, Chain8.continue8]
  rfl

theorem endpoints_eq (header : Packed) :
    endpoints header = Leaf8.endpoints8 (withHeight header) 3 := by
  funext j lo hi
  simp only [endpoints, four_eq, eight_eq, Leaf8.endpoints8, Chain8.batch8, Chain8.batch4]
  split <;> rfl

end leanXMSS.Fast.Chains3
