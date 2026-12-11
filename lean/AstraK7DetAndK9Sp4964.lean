import Init

namespace Astra964
open Lean.Grind
open Fin.IntCast Fin.NatCast

def QuarticLaw := ∀ (R : Type) [CommRing R] (a b c d : R),
  let s := a+b+c+d
  let t := a^2+b^2+c^2+d^2
  let u := a^3+b^3+c^3+d^3
  let e := a*b+a*c+a*d+b*c+b*d+c*d
  let f := a*b*c+a*b*d+a*c*d+b*c*d
  2*e = s^2-t ∧ 3*f = u-s*t+e*s ∧
  4*(a*b*c*d) = s*u-e*t+f*s-(a^4+b^4+c^4+d^4)

theorem newtonFour : QuarticLaw := by
  intro R _ a b c d
  dsimp
  repeat' constructor
  all_goals grind only

def SymplecticLaw := ∀ (R : Type) [CommRing R] (m a b x : R),
  (1-a*x+m*x^2)*(1-b*x+m*x^2) =
  1-(a+b)*x+(a*b+2*m)*x^2-m*(a+b)*x^3+m^2*x^4

theorem quarticReciprocity : SymplecticLaw := by
  intro R _ m a b x
  grind only

theorem quadraticDiscriminant : ∀ r : Int, ∀ v : Int, 0-2*r ≤ v → v ≤ 2*r → v^2-4*r^2 ≤ 0 := by
  intro r v lo hi
  have hp := Int.mul_nonneg (show 0 ≤ 2*r-v by omega) (show 0 ≤ 2*r+v by omega)
  grind

-- Synthetic division: u and v are the coefficients of the forced monic quotient.
def LinearTest {R : Type} [CommRing R] (A B C D x : R) :=
  (((x+A)*x+B)*x+C)*x+D ≠ 0

def QuadraticTest {R : Type} [CommRing R] (A B C D a b : R) :=
  let u := A-a
  let v := B-b-a*u
  ¬ (C = a*v+b*u ∧ D = b*v)

def MonicIrreducible (A B C D : Int) :=
  (∀ x, LinearTest A B C D x) ∧
  (∀ a b c d : Int, ¬ (A = a+c ∧ B = b+d+a*c ∧ C = a*d+b*c ∧ D = b*d))

private theorem liftTest (p : Nat) [NeZero p] (A B C D : Int)
    (hl : ∀ x : Fin p, LinearTest (Int.cast (R := Fin p) A) (Int.cast B) (Int.cast C) (Int.cast D) x)
    (hq : ∀ a b : Fin p, QuadraticTest (Int.cast (R := Fin p) A) (Int.cast B) (Int.cast C) (Int.cast D) a b) :
    MonicIrreducible A B C D := by
  constructor
  · intro x hx
    have h := congrArg (fun z : Int => (Int.cast (R := Fin p) z)) hx
    simp only [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_zero] at h
    exact hl (Int.cast (R := Fin p) x) h
  · intro a b c d ⟨hA,hB,hC,hD⟩
    subst A; subst B; subst C; subst D
    apply hq (Int.cast (R := Fin p) a) (Int.cast (R := Fin p) b)
    simp only [Ring.intCast_add, Ring.intCast_mul]
    constructor <;> grind only

theorem ninthAtTwo : MonicIrreducible 3 4 192 4096 := by
  apply liftTest 11 <;> simp only [LinearTest, QuadraticTest] <;> decide

theorem tenthAtSeven : MonicIrreducible 104 (0-523026) 85648472 678223072849 := by
  apply liftTest 19 <;> simp only [LinearTest, QuadraticTest] <;> decide

-- The two real pair traces are u,v. Testing the vertex and both endpoints
-- of their monic quadratic bounds them in the closed interval [-h,h].
theorem pairBounds (u v h : Rat)
    (left : 0-2*h ≤ u+v) (right : u+v ≤ 2*h)
    (atLeft : 0 ≤ (h+u)*(h+v)) (atRight : 0 ≤ (h-u)*(h-v)) :
    0-h ≤ u ∧ v ≤ h := by
  constructor
  · apply Classical.byContradiction
    intro bad
    have hu : h+u < 0 := by grind
    have hv : 0 < h+v := by grind
    have := OrderedRing.mul_neg_of_neg_of_pos hu hv
    grind
  · apply Classical.byContradiction
    intro bad
    have hv : h-v < 0 := by grind
    have hu : 0 < h-u := by grind
    have := OrderedRing.mul_neg_of_pos_of_neg hu hv
    grind

-- The normalized symmetric cube has trace t(t²-2) and middle coefficient
-- t⁴-3t²+2. At p=7 these necessary equations in u=t² are coprime.
def CubeLaw := ∀ (R : Type) [CommRing R] (u : R),
  (461873167*u-644980973)*(823543*u*(u-2)^2-10816) +
  (0-461873167*u^2+1106854140*u+110224388)*(823543*(u^2-3*u+2)+523026)
  = 246175381295424

theorem symCubeBezout : CubeLaw := by
  intro R _ u
  grind only

def NewtonWitness (s t u v a b q : Int) :=
  s = -a ∧ t+a*s+2*b = 0 ∧ u+a*t+b*s+3*q*a = 0 ∧
  v+a*u+b*t+q*a*s+4*q^2 = 0 ∧
  0 ≤ a^2-4*(b-2*q) ∧ a^2 ≤ 16*q ∧ 0 ≤ b+2*q ∧ 4*q*a^2 ≤ (b+2*q)^2

theorem countedWitnesses :
    NewtonWitness (0-3) 1 (0-567) (0-14111) 3 4 64 ∧
    NewtonWitness (0-104) 1056868 (0-421254392) (0-2107404950972) 104 (0-523026) 823543 := by
  unfold NewtonWitness
  decide

end Astra964
