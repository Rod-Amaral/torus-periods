import TorusFiveArborSurplusSweep
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime]
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι}
variable {c:ι→ℕ}  {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Surplus
variable {x y u v w:ι→ZMod p} {t₀ u₀:ZMod p} {S T U E:Event ι p} {F G B C:Finset (Event ι p)}

theorem one (R:Core F) (L:F.card=p) (V:∀T∈F,Affine T) (D:∀T∈F,Equation T):
    Stack F:=by
  refine ⟨L,?_⟩
  intro S I T J N x X Y
  obtain ⟨v,A⟩:=proper (D _ I)
  have C:=R.distance v ⟨_,mem_filter.mpr ⟨I,A⟩⟩
  have K:touched F v=F:=eq_of_subset_of_card_le (filter_subset _ _) (L.le.trans C)
  have E:Avoids (F \ touched F v) x:=by simp [K,Avoids]
  have H:=collide X Y N (by rwa [K]) (by rwa [K]) E V R.cover
  rw [K,L] at H
  exact lt_irrefl _ H

theorem other (R:Core F) (L:F.card=p+1)
    (I:S∈F) (A:Affects S v) (J:T∈F) (B:¬Affects T v):
    touched F v=F.erase T:=by
  have C:=R.distance v ⟨_,mem_filter.mpr ⟨I,A⟩⟩
  apply eq_of_subset_of_card_le
  · intro E K
    obtain ⟨M,W⟩:=mem_filter.mp K
    exact mem_erase.mpr ⟨by rintro rfl;exact B W,M⟩
  rw [card_erase_of_mem J,L]
  omega

theorem together (R:Core F) (L:F.card=p+1)
    (V:∀T∈F,Affine T) (H:∀T∈F,Crosses T) (D:∀T∈F,Equation T)
    (I:S∈F) (J:T∈F) (N:S≠T) (X:x∈S) (Y:x∈T) (K:U∈F):x∈U:=by
  obtain ⟨u,A,B⟩:=pair_move (V _ J) (V _ I) (H _ J) (D _ I) N X Y
  obtain ⟨v,E,W⟩:=pair_move (V _ I) (V _ J) (H _ I) (D _ J) N.symm Y X
  have C:=other R L I A J B
  have M:=other R L J E I W
  by_contra Z
  have Q:U≠T:=by rintro rfl;exact Z Y
  have O:U≠S:=by rintro rfl;exact Z X
  have G:U∈touched F u:=by rw [C];exact mem_erase.mpr ⟨Q,K⟩
  obtain ⟨t,P⟩:=H _ K _ (mem_filter.mp G).2 x
  have M₀:move x u t∉S:=by
    intro B₀
    have Q₁:=(V S I).once A B₀ (t₀:=t) (u₀:=0) (by rwa [zero_move])
    exact Z (by rwa [Q₁,zero_move] at P)
  have B₀:Avoids (F \ touched F v) (move x u t):=by
    intro T₀ T₁
    have D₀:T₀=S:=by
      rw [M,mem_sdiff,mem_erase] at T₁
      exact Classical.byContradiction fun E=>T₁.2 ⟨E,T₁.1⟩
    rwa [D₀]
  have M₁:=collide P (stays B Y t) Q (by rw [M];exact mem_erase.mpr ⟨O,K⟩)
    (mem_filter.mpr ⟨J,E⟩) B₀ V R.cover
  rw [M,card_erase_of_mem I,L] at M₁
  omega

theorem two (R:Core F) (L:F.card=p+1)
    (V:∀T∈F,Affine T) (H:∀T∈F,Crosses T) (D:∀T∈F,Equation T):Fan F:=by
  have G:=fun S I T J N x X Y U K=>together R L V H D (S:=S) (T:=T) (x:=x) I J N X Y (U:=U) K
  refine ⟨L,?_,G⟩
  by_contra W
  obtain ⟨E,K⟩:=card_pos.mp (show 0<F.card by omega)
  have A:Stack (F.erase E):=by
    refine ⟨by rw [card_erase_of_mem K,L];omega,?_⟩
    intro S I T J N x X Y
    exact W ⟨x,G _ (mem_erase.mp I).2 _ (mem_erase.mp J).2 N x X Y⟩
  exact A.covers (fun _ T=>H _ (mem_erase.mp T).2) (fun _ T=>D _ (mem_erase.mp T).2)
    (R.needed _ (erase_ssubset K))

end Surplus

end Repair

end Torus.Compression
