import TorusFiveArborOrbitRayRestore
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


structure Slice (n:ℕ) (W X₀ F:Pt→K) (s:ℕ) (g:ℕ→K[X]):Prop where
  le:s≤n
  size:∀j,(g j).natDegree≤n-j
  nz:g s≠0
  above:∀j,s<j→g j=0
  exact:F=restore n W X₀ g

theorem Viewpoint.slice (P:Viewpoint S O W X₀) (H:Shape n F) (Z:F≠0)
    (D:n+1<p) (V:W u≠0):∃s g,Slice n W X₀ F s g:=by
  obtain ⟨G,Q,E⟩:=P.transform H
  obtain ⟨g,R,B,C⟩:=Q.view
  have Y:F=restore n W X₀ g:=by
    apply sub_eq_zero.mp
    apply (H.sub (P.restore_shape g n)).across D P.fw V
    intro x h
    rw [restore_eval R h,←C,E x h,div_mul_cancel₀ _ (pow_ne_zero n h),sub_self]
  let U:= (range (n+1)).filter fun i=>g i≠0
  have J:U.Nonempty:=by
    by_contra L
    apply Z
    rw [Y]
    funext x
    unfold restore
    apply sum_eq_zero
    intro i I
    have X:g i=0:=by
      by_contra W₁
      exact L ⟨i,mem_filter.mpr ⟨I,W₁⟩⟩
    simp [X,binary]
  have A:=mem_filter.mp (max'_mem U J)
  refine ⟨U.max' J,g,⟨Nat.lt_succ_iff.mp (mem_range.mp A.1),R,A.2,?_,Y⟩⟩
  intro i W₁
  by_cases L:n < i
  · exact B _ L
  by_contra K₁
  exact W₁.not_ge (le_max' U i (mem_filter.mpr ⟨mem_range.mpr (by omega),K₁⟩))

theorem Slice.top (G:Slice n W X₀ F s g) (P:Viewpoint S O W X₀) (H:F O≠0):s=n:=by
  apply le_antisymm G.le
  by_contra! L
  apply H
  rw [G.exact,restore]
  apply sum_eq_zero
  intro i _
  by_cases I:s < i
  · simp [G.above _ I,binary]
  exact P.binary_vanish (by omega) _

theorem Slice.inside (G:Slice n W X₀ F s g) (x:Pt):
    charts n g x=charts s g x:=by
  unfold charts
  symm
  apply sum_subset (range_mono (Nat.add_le_add_right G.le 1))
  intro i _ V
  rw [G.above i (by have:=mt mem_range.mpr V;omega),eval_zero,zero_mul]

theorem Slice.equation (G:Slice n W X₀ F s g) (V:W u≠0) (Y:F u=0):
    (g s).eval (coord W X₀ u).1*(coord W X₀ u).2^s=
      ∑j∈range s,(-g j).eval (coord W X₀ u).1*(coord W X₀ u).2^j:=by
  rw [G.exact,restore_eval G.size V,G.inside] at Y
  have E:=(mul_eq_zero.mp Y).resolve_right (pow_ne_zero n V)
  rw [charts,sum_range_succ] at E
  simp only [eval_neg,neg_mul,sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right E

end
end Torus.OrbitRay
