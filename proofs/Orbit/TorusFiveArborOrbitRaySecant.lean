import TorusFiveArborOrbitRayStart
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable [Fact p.Prime]
local notation "K" => ZMod p
local notation "Pt" => XY p
variable {F G W X₀:XY p→ZMod p} {O j₀ u v:XY p} {S:Finset (XY p)} {k h m:ℕ}
open ArcGap TangentProof Interp
variable {I:Type} [Fintype I] {U:I→XY p} {T:Tangents S d}
variable {f g:ℕ→(ZMod p)[X]} {A B:(ZMod p)[X]}

theorem Viewpoint.binary_hit (P:Viewpoint S O W X₀) (H:Arc S) (L:n+1<S.card)
    (Q:A.natDegree≤n) (Z:A≠0):∃u∈S.erase O,binary n W X₀ A u≠0:=by
  by_contra! R
  apply Z
  have E:Function.Injective (axis S O W X₀):=fun i j e=>
    Subtype.ext (P.frame.inject H P.mem P.hz i.property j.property e)
  apply eq_of_natDegree_lt_card_of_eval_eq A 0 E
  · intro i
    have V:=P.hz i.val i.property
    have B:=R i.val i.property
    rw [binary_eval V Q] at B
    rw [eval_zero]
    exact (mul_eq_zero.mp B).resolve_right (pow_ne_zero n V)
  rw [Fintype.card_coe,card_erase_of_mem P.mem,natDegree_zero]
  omega

theorem Slice.truncate (G:Slice n W X₀ F s g) (x:Pt):
    F x=∑j∈range (s+1),binary (n-j) W X₀ (g j) x:=by
  rw [G.exact,restore]
  symm
  apply sum_subset (range_mono (Nat.add_le_add_right G.le 1))
  intro i _ V
  rw [G.above i (by have:=mt mem_range.mpr V;omega)]
  simp [binary]

theorem Slice.positive (G:Slice n W X₀ F s g) (P:Viewpoint S O W X₀) (H:Arc S)
    (L:n+1<S.card) (V:∀u∈S,F u=0):0<s:=by
  by_contra! J
  obtain rfl:=Nat.eq_zero_of_le_zero J
  obtain ⟨u,Q,R⟩:=P.binary_hit H L (G.size 0) G.nz
  have T:=V u (mem_erase.mp Q).2
  rw [G.truncate,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero] at T
  exact R T

theorem Slice.pair (G:Slice n W X₀ F 1 g) (x:Pt):
    F x=binary n W X₀ (g 0) x+binary (n-1) W X₀ (g 1) x:=by
  rw [G.truncate,sum_range_succ,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero]

theorem Viewpoint.binary_link (P:Viewpoint S O W X₀) (n:ℕ) (A:K[X]) (x:Pt) (t:K):
    binary n W X₀ A (link O x t)=t^n*binary n W X₀ A x:=by
  rw [binary,binary,mul_sum]
  apply sum_congr rfl
  intro i I
  have J:i≤n:=Nat.lt_succ_iff.mp (mem_range.mp I)
  rw [affine P.fw,affine P.fx,P.frame.vanish.1,P.frame.vanish.2,sub_zero,sub_zero,
    zero_add,zero_add,mul_pow,mul_pow]
  calc
    _ = (t^(n-i)*t^i)*(A.coeff i*(W x^(n-i)*X₀ x^i)) := by ring
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel J]

theorem Slice.secant (G:Slice n W X₀ F 1 g) (P:Viewpoint S O W X₀)
    (V:F u=0) (t:K):
    F (link O u t)=t^(n-1)*(1-t)*binary (n-1) W X₀ (g 1) u:=by
  rw [G.pair] at V
  rw [G.pair,P.binary_link,P.binary_link,eq_neg_of_add_eq_zero_left V,
    show t^n=t^(n-1)*t by rw [←pow_succ,Nat.sub_add_cancel G.le]]
  ring

end
end Torus.OrbitRay
