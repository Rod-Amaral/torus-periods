import TorusFiveNoModel

/-! Any uniform 2,2,1 pattern with a common second digit in each of
    its double cells has a forbidden determinant modulo twenty-five. -/
namespace Torus.Five.Balanced
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

structure Lift where
  center : K → ℤ
  radius : K → ℤ
  left : K → ℤ
  right : K → ℤ
  middle : K → ℤ
  nz : ∀ i, (radius i:K) ≠ 0

namespace Lift
variable (F : Lift)

def model : Model where
  X i := F.center i
  U i := F.left i
  V i := F.right i
  E i := F.middle i
  L := 1

def x0 (i : K) := rep i + 5 * F.center i
def xL (i : K) (a : ℤ) := F.x0 i + 5*a*F.radius i
def xR (i : K) (a : ℤ) := F.x0 i + 10*a*F.radius i

def determinant (i j : K) (a b : ℤ) :=
  let k := mid i j
  (F.xL i a-F.x0 k)*(1+5*F.right j-5*F.middle k) -
  (F.xR j b-F.x0 k)*(-1+5*F.left i-5*F.middle k)

def part (i j : K) (a b : ℤ) :=
  let k := mid i j
  delta i j + F.center i + F.center j - 2*F.center k + a*F.radius i + 2*b*F.radius j +
  (F.xL i a-F.x0 k)*(F.right j-F.middle k) - (F.xR j b-F.x0 k)*(F.left i-F.middle k)

theorem det (i j : K) (a b : ℤ) : F.determinant i j a b = 5 * F.part i j a b := by
  simp only [determinant,part,xL,xR,x0]
  linear_combination -(dc i j)

theorem residual (i j : K) (a b : ℤ) :
    (F.part i j a b : K) =
      F.model.R i j + (a:K)*F.radius i + 2*(b:K)*F.radius j := by
  have five : (5:K) = 0 := by decide
  have ten : (10:K) = 0 := by decide
  have l : i-mid i j = -((j-i)*3) := by
    apply mul_left_cancel₀ (by decide : (2:K) ≠ 0)
    linear_combination -(twice i j)+(j-i)*five
  have r : j-mid i j = (j-i)*3 := by
    apply mul_left_cancel₀ (by decide : (2:K) ≠ 0)
    linear_combination -(twice i j)-(j-i)*five
  rw [Model.formula]
  simp only [part,model,xL,xR,x0,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
    cast_rep,five,ten,zero_mul,add_zero,l,r]
  ring

theorem obstruction :
    ∃ (i j : K) (a b : ℤ), i ≠ j ∧ (a=1 ∨ a= -1) ∧ (b=1 ∨ b= -1) ∧
      (25:ℤ) ∣ F.determinant i j a b := by
  by_contra no
  apply F.model.impossible (fun i => (F.radius i:K)) F.nz one_ne_zero
  intro i j ij
  have nz (a b : ℤ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) : (F.part i j a b:K) ≠ 0 := by
    intro e
    obtain ⟨q,hq⟩ := five_dvd _ e
    exact no ⟨i,j,a,b,ij,ha,hb,q,by rw [F.det,hq];ring⟩
  refine ⟨?_,?_,?_,?_⟩
  · simpa [residual] using nz 1 1 (Or.inl rfl) (Or.inl rfl)
  · simpa [residual,sub_eq_add_neg] using nz 1 (-1) (Or.inl rfl) (Or.inr rfl)
  · simpa [residual,sub_eq_add_neg] using nz (-1) 1 (Or.inr rfl) (Or.inl rfl)
  simpa [residual,sub_eq_add_neg] using nz (-1) (-1) (Or.inr rfl) (Or.inr rfl)

#print axioms obstruction
end Lift
end Torus.Five.Balanced
