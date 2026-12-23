import TorusFiveArborOrbitRayThin
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

variable [Fintype I] {d:(ZMod 3)→F} {g:(ZMod 3)→Fin t}

theorem Thin.remain {e:F} (B:Thin f w c e z) (L:∀i∈U,slope f c i≠e) (y:Fin t):
    (fibre U w y).card≤2:=by
  have E:Set.InjOn (slope f c) (fibre U w y:Set I):=by
    intro i X j Y Q
    exact B.clean i j ((mem_fibre.mp X).2.trans (mem_fibre.mp Y).2.symm) Q
      (L _ (mem_fibre.mp X).1)
  have D:(fibre U w y).image (slope f c)⊆univ.erase e:=by
    intro x X
    obtain ⟨i,Y,rfl⟩:=mem_image.mp X
    exact mem_erase.mpr ⟨L _ (mem_fibre.mp Y).1,mem_univ _⟩
  rw [←card_image_of_injOn E]
  exact (card_le_card D).trans (by simp [card_erase_of_mem,ZMod.card])

theorem Thin.minor {e:F} (B:Thin f w c e z) (Q:y≠z):
    (fibre univ w y).card≤2:=by
  have D:fibre univ w y⊆fibre (univ \ strip f c e) w y:=by
    intro i H
    exact mem_fibre.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun N=>Q ((mem_fibre.mp H).2.symm.trans
      (B.mark _ (mem_part.mp N).2))⟩,(mem_fibre.mp H).2⟩
  apply (card_le_card D).trans
  exact B.remain (fun i J L=>(mem_sdiff.mp J).2 (mem_part.mpr ⟨mem_univ _,L⟩)) y

theorem Thin.twice {e:F} (B:Thin f w c e z) (U:Finset I) (T:Finset (Fin t))
    (Y:∀i∈U,w i∈T):U.card≤2*T.card+2:=by
  let V:=U \ strip f c e
  have P:∀i∈V,w i∈T:=fun i J=>Y i (mem_sdiff.mp J).1
  have L:=sum_le_card_nsmul T (fun y=>(fibre V w y).card) 2
    (fun y _=>B.remain (fun i J L=>(mem_sdiff.mp J).2 (mem_part.mpr ⟨mem_univ _,L⟩)) y)
  unfold fibre at L
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem P,smul_eq_mul] at L
  have K:=card_sdiff_add_card_inter U (strip f c e)
  have N:=(card_le_card (inter_subset_right (s₁:=U) (s₂:=strip f c e))).trans B.few
  unfold V at L
  omega

end Torus.Near.Trit
