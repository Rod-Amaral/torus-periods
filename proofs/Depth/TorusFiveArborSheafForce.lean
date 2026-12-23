import TorusFiveArborSheafShrink
namespace Torus.Pencil.Arbor.Depth.Sheaf
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}
variable {f:ℕ→ZMod p} {v₁ v₂:ZMod p}
open Torus.Pencil.Arbor.Depth.Reciprocal
variable {e c : ℕ} {X Z:ℤ}

def Rigid (p h d:ℕ) (g:ℕ→ℤ) (f:ℕ→ZMod p):Prop:=
  ∀i u:ZMod p,PartialPrefix p h d (child g i) (f ∘ put i) u →
    0<groupSize p h (f ∘ put i) u →
    p*groupSize p h (f ∘ put i) u≤groupSize p (h+1) f u ∧
    (groupSize p (h+1) f u≤p*groupSize p h (f ∘ put i) u →
      PartialPrefix p (h+1) d g f u)

theorem rigidity (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (K:0<k) (L:k≤b) (C:p^(k-1)≤Reciprocal.coverage p k U)
    (B:Block p j (h+1) σ z g) (E:j+(h+1)=b+1) (I:∀x<p^(h+1),σ x∈V)
    (G:∀x∈V,∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (S:0<j) (J:j≤k)
    (Y:Lip p g) (Z:Tint p (h+1) e g f) (D:e<d):Rigid p h d g f:=by
  intro i u T N
  obtain ⟨x,X⟩:=card_pos.mp N
  obtain ⟨X,A⟩:=mem_filter.mp X
  have W:=mem_range.mp X
  have V₁:=shrink H P R K L C B E I G S J Y T W A
  let V₂:=(range (p^(h+1))).filter (fun y=>f y=u)
  have M:cluster p (h+1) d g (put i x)⊆V₂:=by
    intro w W₁
    obtain ⟨W₂,F₁⟩:=mem_filter.mp W₁
    exact mem_filter.mpr ⟨W₂,((Z.diff (put_lt i W) (mem_range.mp W₂)).mpr
      (dvd_trans (pow_dvd_pow _ D) F₁)).symm.trans A⟩
  refine ⟨V₁.trans (card_le_card M),?_⟩
  intro F₁ w W₁ C₁ y Y₁ A₁
  have O:=eq_of_subset_of_card_le M (show V₂.card≤_ from F₁.trans V₁)
  have B₁:=mem_filter.mp (show w∈cluster p (h+1) d g (put i x) by
    rw [O];exact mem_filter.mpr ⟨mem_range.mpr W₁,C₁⟩)
  have B₂:=mem_filter.mp (show y∈cluster p (h+1) d g (put i x) by
    rw [O];exact mem_filter.mpr ⟨mem_range.mpr Y₁,A₁⟩)
  simpa only [sub_sub_sub_cancel_right] using dvd_sub B₂.2 B₁.2

end Torus.Pencil.Arbor.Depth.Sheaf
