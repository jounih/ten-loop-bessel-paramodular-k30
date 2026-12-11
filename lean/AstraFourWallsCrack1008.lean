import Init

namespace Astra1008

-- Coefficients of N₀ in the ranks. Finite Betti corrections are separate.
def densities (v e f t : Int) : Int × Int × Int × Int :=
  let a := v
  let b := e - a
  let c := f - b
  (a, b, c, t - c)

def KuhnCounts : Prop :=
  densities 1 15 50 60 = (1, 14, 36, 24) ∧ (24 : Int) = 60 - 36

theorem kuhn : KuhnCounts := by constructor <;> rfl
theorem outer : (24 : Int) - 1 = 23 := rfl
theorem inner : (36 : Int) - 14 = 22 := rfl
theorem excess : ((24 : Int) - 1) - (36 - 14) = 1 := rfl
theorem acoustic : ((1 : Int) - 1) - (3 - 3) = 0 := rfl

def m (b : Bool) : Int := if b then -1 else 1

private theorem accumulate (xs : List Bool) (b : Bool) :
    xs.foldl (fun p x => p * m x) (m b) = m (xs.foldl Bool.xor b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have h : m b * m x = m (b.xor x) := by cases b <;> cases x <;> decide
    rw [h, ih]

def BinaryScanLaw : Prop := ∀ flips : List Bool,
  flips.foldl (fun p b => p * m b) 1 =
    if flips.foldl Bool.xor false then -1 else 1

theorem binaryScan : BinaryScanLaw := fun flips => accumulate flips false

end Astra1008
