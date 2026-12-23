import TorusFiveRowSpan
namespace Torus.RowGraph
open Finset Torus.Tree
variable {I : Type} {t : ℕ}
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y s : ZMod p}


def form (S : Finset F) (a b : F) := ∏ t∈S, (b-t*a)

theorem form_space (S : Finset F) (X Y : I→F) (a b c : F) :
    (fun i => form S (c*(X i-a)) (c*(Y i-b))) ∈ space X Y (S.card+1) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa only [form,prod_empty,card_empty,pow_zero,mul_one] using
      (monomial X Y (t:=1) (k:=0) (l:=0) (by decide))
  | @insert s S hs ih =>
    rw [card_insert_of_notMem hs]
    convert affine_mul (-s*c) c (s*c*a-c*b) ih using 1
    funext j
    rw [form,prod_insert hs,form]
    ring

theorem form_eq (f : F→F) (u : F) (ne : x≠y) :
    form (absent f u) (y-x) (f y-f x) =
    factors f u (slope f x y)*(y-x)^(absent f u).card := by
  unfold form factors
  rw [←prod_const,←prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by rw [sub_mul,line_eq f ne]

def sizeClass (f : F→F) (t : ℕ) := univ.filter (fun y => mass f y=t)

theorem Oblique.pair_identity (h : Oblique f) (eq : rowSize f x=rowSize f y)
    (diff : f x≠f y) :
    form (absent f x) (y-x) (f y-f x)+form (absent f y) (y-x) (f y-f x)=0 := by
  have ne : x≠y := mt (congrArg f) diff
  have nz : slope f x y≠0 := div_ne_zero (sub_ne_zero.mpr diff.symm) (sub_ne_zero.mpr ne.symm)
  have ex := h.identity ne (Or.inr nz)
  have ey := h.identity ne.symm (Or.inr (by rwa [symmetry f x y]))
  have de : defects f x=defects f y := by unfold defects; rw [eq]
  rw [symmetry f x y,weight_flip f ne,←de] at ey
  have w : weight f x y≠0 := by
    intro t
    rw [t,mul_zero] at ex
    exact (pow_ne_zero _ nz) (neg_eq_zero.mp ex.symm)
  rw [form_eq f _ ne,form_eq f _ ne,h.missing_size,h.missing_size,←de,←add_mul]
  have zero : factors f x (slope f x y)+factors f y (slope f x y)=0 := by
    apply mul_right_cancel₀ w
    rw [add_mul,ex,←ey,mul_neg,neg_add_cancel,zero_mul]
  rw [zero,zero_mul]

#print axioms Oblique.pair_identity
end Torus.RowGraph
