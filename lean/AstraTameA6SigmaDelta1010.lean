import Init

namespace Astra1010

def total (s : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total s n + s n

-- Name the higher-order statement for the first-order Probe 866 grammar.
def conservationAt (n : Nat) : Prop :=
  ∀ (x q r : Nat → Int),
    (∀ t, t < n → r (t+1) = x t + r t - 17 * q t) →
    17 * total q n + r n = total x n + r 0

theorem conservation (n : Nat) : conservationAt n := by
  induction n with
  | zero => intro x q r _; simp [total]
  | succ n ih =>
    intro x q r h
    have prior := ih x q r (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have last := h n (Nat.lt_succ_self n)
    simp only [total]
    omega

theorem generalBound : 2^11 * 3^5 * 5^5 = 1555200000 ∧ 1555200000 < 35^6 := by decide

theorem rankOneBound : 2^11 * 3^3 * 5^3 = 6912000 ∧ 6912000 < 14^6 := by decide

end Astra1010
