import TorusFiveArborDuetSmall
namespace Torus.Pencil.Arbor.Depth.Duet
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

noncomputable def hits (a d:ℕ) (z:ℕ→ℤ) (i l:F) (x:ℕ) (r:F):Finset ℕ:=
  (range (3^(a+1))).filter fun y=>l≠i ∧
    matchAt 3 d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x))

noncomputable def off (a d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A i l:F) (x:ℕ):Finset ℕ:=
  (range (3^(a+1))).filter fun y=>f (put l y)=A ∧ ¬Related d z (put i x) (put l y)

theorem Small.hits (U:Small (a+1) d q z f A) (H:Lip 3 z)
    (X:x<3^(a+1)) (I:f (put i x)=A) (R:r≠0) (l:F):
    (Duet.hits a d z i l x r).card ≤ q:=by
  have K:=U.bound _ (put_lt i X) I r R
  rw [load_step H] at K
  have W:mass 3 (a+1) d z i x r l≤cross (a+1) d r z i x:=
    single_le_sum (f:=mass 3 (a+1) d z i x r) (fun _ _=>Nat.zero_le _) (mem_univ l)
  have Y:=W.trans ((Nat.le_add_right _ _).trans K)
  unfold Duet.hits
  rw [card_filter]
  exact Y

theorem Small.off (U:Small (a+1) d q z f A) (H:Lip 3 z) (L:l≠i)
    (X:x<3^(a+1)) (I:f (put i x)=A):
    (Duet.off a d z f A i l x).card≤2*q:=by
  have E:Duet.off a d z f A i l x⊆Duet.hits a d z i l x 1 ∪ Duet.hits a d z i l x 2:=by
    intro y Y
    obtain ⟨K,J,Z⟩:=mem_filter.mp Y
    obtain ⟨r,R,V⟩:=U.ratio L X (mem_range.mp K) I J Z
    rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨K,L,V⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨K,L,V⟩)
  apply (card_le_card E).trans
  exact (card_union_le _ _).trans (by rw [two_mul];exact Nat.add_le_add (U.hits H X I (by decide:(1:F)≠0) l) (U.hits H X I (by decide:(2:F)≠0) l))

theorem Small.common (U:Small (a+1) d q z f A) (H:Lip 3 z) (L:l≠i)
    (X:x<3^(a+1)) (Y:y<3^(a+1)) (I:f (put l x)=A) (J:f (put l y)=A)
    (big:4*q<groupSize 3 (a+1) (f ∘ put i) A):
    Related d z (put l x) (put l y):=by
  by_contra Z
  let V:=Duet.off a d z f A l i
  have E:(range (3^(a+1))).filter (fun w=>(f ∘ put i) w=A)⊆V x ∪ V y:=by
    intro w W
    obtain ⟨K,D₁⟩:=mem_filter.mp W
    by_cases M:Related d z (put l x) (put i w)
    · apply mem_union_right
      refine mem_filter.mpr ⟨K,D₁,fun B'=>Z ?_⟩
      unfold Related at *
      simpa only [sub_sub_sub_cancel_left] using dvd_sub M B'
    exact mem_union_left _ (mem_filter.mpr ⟨K,D₁,M⟩)
  have R:groupSize 3 (a+1) (f ∘ put i) A≤2*q+2*q:=
    (card_le_card E).trans ((card_union_le _ _).trans
      (Nat.add_le_add (U.off H L.symm X I) (U.off H L.symm Y J)))
  omega
end Torus.Pencil.Arbor.Depth.Duet
