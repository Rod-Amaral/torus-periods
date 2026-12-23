import TorusFiveMirrorIdentity
namespace Torus.Mirror
open Finset Torus.Tree Torus.RowGraph
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y : ZMod p}

theorem field_sum (odd : 2<p) : ∑ v:F, v=0 := by
  have neg := Equiv.sum_comp (Equiv.neg F) (fun v => v)
  simp only [Equiv.neg_apply] at neg
  rw [Finset.sum_neg_distrib] at neg
  apply mul_left_cancel₀ (RowGraph.two_ne odd)
  linear_combination -neg

theorem rest_sum (odd : 2<p) (hx : x≠0) : ∑ i∈rest x, i = -x := by
  have e := sum_erase_add (univ.erase (0:F)) (fun i => i) (show x∈univ.erase 0 by simp [hx])
  have g := sum_erase_add univ (fun i : F => i) (mem_univ 0)
  rw [field_sum odd] at g
  unfold rest
  linear_combination e + g

theorem rest_const (hx : x≠0) (v : F) : ∑ _i∈rest x, v = -(2*v) := by
  have e := card_erase_add_one (mem_univ (0:F))
  have g := card_erase_add_one (show x∈univ.erase 0 by simp [hx])
  have cnt : (rest x).card+2=p := by
    rw [card_univ,ZMod.card] at e
    unfold rest
    omega
  have h := congrArg (fun n : ℕ => (n:F)) cnt
  simp only [Nat.cast_add,Nat.cast_ofNat,ZMod.natCast_self] at h
  rw [sum_const,nsmul_eq_mul]
  linear_combination v*h

theorem Clean.coeff_eq (h : Clean f) (odd : 2<p) (hx : x≠0) :
    coeff f x = -(∑ i∈rest x, slope f x i) := by
  have e := sum_sdiff (subset_univ ((rest x).image (slope f x))) (f:=fun i => i)
  rw [field_sum odd,sum_image (h x hx)] at e
  exact eq_neg_of_add_eq_zero_left e

def alter (f : F→F) (a i : F) := i^2+a*f i
def delta (f : F→F) (x : F) := -(∑ i∈rest x, slope f x i)

theorem alter_slope (f : F→F) (a : F) (ne : x≠y) :
    slope (alter f a) x y=x+y+a*slope f x y := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne.symm)
  rw [line_eq _ ne,alter,alter]
  linear_combination -a*line_eq f ne

theorem alter_coeff (odd : 2<p) {a : F} (h : Clean (alter f a)) (hx : x≠0) :
    coeff (alter f a) x = 3*x+a*delta f x := by
  rw [h.coeff_eq odd hx]
  have e : (∑ i∈rest x, slope (alter f a) x i)=∑ i∈rest x, (x+i+a*slope f x i) :=
    sum_congr rfl fun _ hi => alter_slope _ _ (Ne.symm (mem_erase.mp hi).1)
  rw [e,sum_add_distrib,sum_add_distrib,rest_const hx,rest_sum odd hx,←mul_sum,delta]
  ring

#print axioms alter_coeff
end Torus.Mirror
