import TorusFiveRowRank
import TorusFiveStripFour
namespace Torus.Mirror
open Finset Torus.Tree Torus.RowGraph
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y : ZMod p}

def rest (x : F) := (univ.erase (0:F)).erase x
def omitTwo (x y : F) := (rest x).erase y
def wtPair (f : F→F) (x y : F) :=
  ∏ z∈omitTwo x y, (slope f x y-slope f x z)
def Clean (f : F→F) := ∀ x, x≠0 → Set.InjOn (slope f x) ↑(rest x)

theorem product (hx : x≠0) (hy : y≠0) (ne : x≠y) :
    (∏ z∈omitTwo x y, (x-z))*(x-y)*x= -1 := by
  have a : y∈rest x := by simp [rest,ne.symm,hy]
  have e : rest x = (univ.erase x).erase 0 := by ext; simp [rest,and_comm]
  rw [omitTwo,prod_erase_mul _ _ a,e]
  have h := prod_erase_mul (univ.erase x) (fun z => x-z)
    (show (0:F)∈univ.erase x by simp [hx.symm])
  simpa only [sub_zero,field_product] using h

theorem flip (f : F→F) (hx : x≠0) (hy : y≠0) (ne : x≠y) :
    wtPair f y x*x = -(wtPair f x y*y) := by
  let a : F := ∏ z ∈ omitTwo x y, (x-z)
  let b : F := ∏ z ∈ omitTwo x y, (y-z)
  have o : omitTwo x y=omitTwo y x := by ext z; simp [omitTwo,rest,and_left_comm]
  have A : a*(x-y)*x= -1 := product hx hy ne
  have B : b*(y-x)*y= -1 := by unfold b;rw [o];exact product hy hx ne.symm
  have ab : b*y= -(a*x) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne.symm)
    rw [mul_right_comm,B,neg_mul,←mul_neg,neg_sub,mul_right_comm,A]
  have an : a≠0 := by
    intro v
    rw [v,zero_mul,zero_mul] at A
    exact zero_ne_one (neg_eq_zero.mp A.symm).symm
  have E : wtPair f y x*b=wtPair f x y*a := by
    unfold wtPair
    rw [←o,symmetry f x y]
    dsimp [a,b]
    rw [←prod_mul_distrib,←prod_mul_distrib]
    apply prod_congr rfl
    intro z hz
    obtain ⟨zy,hz⟩ := mem_erase.mp hz
    have zx := (mem_erase.mp hz).1
    linear_combination line_eq f ne + line_eq f zy.symm - line_eq f zx.symm
  have eq := congrArg (fun w => w*y) E
  simp only [mul_assoc,ab] at eq
  apply mul_left_cancel₀ an
  linear_combination -eq

#print axioms flip
end Torus.Mirror
