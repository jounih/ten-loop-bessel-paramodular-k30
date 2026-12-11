import Init

namespace Astra1006

theorem telescoping : 3*21845 = 65535 ∧ 5*13107 = 65535 ∧ 17*3855 = 65535 ∧ 257*255 = 65535 ∧ 65535 = 2^16-1 := by decide

def prod17 (x : Nat) : Nat :=
  let u := (x <<< 4) - x
  u + (u <<< 8)

def prod257 (x : Nat) : Nat := (x <<< 8) - x

def high (z : Nat) : Nat := (z + 65535) / 65536

theorem div17Exact (k : Nat) (h : k ≤ 65535) : high (prod17 (17*k)) = k := by
  simp [high, prod17, Nat.shiftLeft_eq, Nat.mul_comm] <;> omega

theorem div257Exact (k : Nat) (h : k ≤ 65535) : high (prod257 (257*k)) = k := by
  simp [high, prod257, Nat.shiftLeft_eq, Nat.mul_comm] <;> omega

theorem squaredBounds : 2^2*17 = 68 ∧ 18^2 = 324 ∧ 68 < 324 ∧ 68*36 < 20*324 := by decide

-- Clear the common denominator 49 in the second row of the GG matrices.
def eigen (a b c d t : Int) : Prop :=
  a*(-245)+b*16 = t*(-245) ∧ c*(-245)+49*d*16 = 49*t*16

theorem hecke37 : eigen (0 - 38708) (0 - 302820) (0 - 158208) (0 - 68372) (0 - 18932) := by unfold eigen; decide
theorem hecke41 : eigen (0 - 185708) (0 - 10780) (0 - 5632) (0 - 186764) (0 - 185004) := by unfold eigen; decide

end Astra1006
