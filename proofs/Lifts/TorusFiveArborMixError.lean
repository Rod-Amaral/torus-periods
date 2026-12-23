import TorusFiveArborMixTotal
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ℤ} {Q:Finset (ZMod p×ZMod p)}

def reduced (D:Curve p) (f:F→ℤ) (y v:F):ℤ:=∑x,f x*f (maps D y v (rev y x))

def Good (D:Curve p) (v y:F):Prop:=delta D y≠0 ∧ v≠y

theorem error (U:∀x,|f x|≤p) (N:delta D v≠0) (B:v≠y):
    pair D f v (flip D v y)≤reduced D f y v+4*(p:ℤ)^2:=by
  let g:=fun x=>f x*f (flip D (flip D v y) (flip D v x))-f x*f (maps D y v (rev y x))
  have L (x:F):g x≤2*(p:ℤ)^2:=by
    have X (z:F):|f x*f z|≤(p:ℤ)^2:=by
      rw [abs_mul,pow_two]
      exact mul_le_mul (U x) (U z) (abs_nonneg _) (by positivity)
    unfold g
    exact (sub_le_sub (le_trans (le_abs_self _) (X _))
      (neg_le.mpr ((neg_le_abs _).trans (X _)))).trans_eq (by ring)
  have E:∑x,g x=∑x∈({v,y}:Finset F),g x:=by
    symm
    apply sum_subset (subset_univ _)
    intro x _ R
    simp only [mem_insert,mem_singleton,not_or] at R
    unfold g
    rw [freeze_pair N B R.1 R.2]
    exact sub_self _
  rw [←sub_le_iff_le_add',pair,reduced,←sum_sub_distrib]
  change ∑x,g x≤_
  rw [E,sum_pair B]
  linarith only [L v,L y]

def good (D:Curve p) (T:Finset F) (v:F):Finset F:=
  univ.filter (fun y=>Good D v y ∧ flip D v y∈T)

theorem reorder (D:Curve p) (T:Finset F) (f:F→ℤ):
    ∑v∈T,∑y∈good D T v,reduced D f y v=∑y,score D T f y:=by
  unfold good score pool Good reduced
  simp_rw [sum_filter]
  rw [sum_comm]
  simp only [and_assoc]

#print axioms error

end
end Torus.Mirror.Spin.Mixing
