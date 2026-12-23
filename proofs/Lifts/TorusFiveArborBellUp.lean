import TorusFiveArborBellBoard
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}


namespace Bell
open Genuine

theorem Fits.small (H:Fits m k f V) (hm:0<m) (S:Finset ι) (D:S⊆V) (J:Joint m f S):
    S.card≤k:=by
  obtain ⟨u,U,T⟩:=J.interpolate hm
  have B:pick m u f S⊆pick m u f V:=filter_subset_filter _ D
  rw [T] at B
  exact (card_le_card B).trans (H u U)

theorem shrink_joint (R:0<r) (A:Joint (r*m) (scale r ∘ f) V):Joint m f V:=by
  intro i I j J d D B
  have L:(r:ℤ)*(f i).2≡(r:ℤ)*(f j).2 [ZMOD ↑(r*d:ℕ)]:=by
    rw [Nat.cast_mul]
    exact B.mul_left'
  have K:=A i I j J _ (Nat.mul_dvd_mul_left _ D) L
  rw [Nat.cast_mul] at K
  exact Int.ModEq.mul_left_cancel' (Int.natCast_ne_zero.mpr R.ne') K

theorem Fits.up (H:Fits m k f V) (R:0<r) (M:0<m):
    Fits (r*m) k (larger r k f) (addColumns r m k V):=by
  intro u U
  have X:pick (r*m) u (flat k) (spare r m ×ˢ univ)=
      pick (r*m) (fun y=>0*y+u 0) (flat k) (spare r m ×ˢ univ):=by
    ext i; simp [pick,flat]
  rw [larger,addColumns,joint,card_disjSum,X,flat_pick,card_product,spare_count R M,
    card_univ,Fintype.card_fin]
  split
  · rw [zero_mul,add_zero]
    exact H.small M _ (filter_subset _ _) (shrink_joint R (joint_pick U))
  next N=>
    have Z:pick (r*m) u (scale r ∘ f) V=∅:=by
      apply eq_empty_of_forall_notMem
      intro i I
      apply N
      have A:=(mem_filter.mp I).2
      have B:=U r (dvd_mul_right r m) ((scale r ∘ f) i).2 0
        (by simp [scale,Int.modEq_iff_dvd])
      exact ((A.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right r m))).trans B).dvd_iff.mp
        (dvd_mul_right _ _)
    rw [Z,card_empty,zero_add,one_mul]

end Bell


end Rect

end Torus.Projection.Energy.Fill
