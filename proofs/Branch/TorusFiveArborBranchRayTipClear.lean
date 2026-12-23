import TorusFiveArborBranchRayTipHit
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tips
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.Tip
variable {J L H₀:ZMod 3}

theorem clear (H:Lip 3 z)
    (P:PartialPrefix 3 (m+1) d z f A)
    (K:PartialPrefix 3 m d (child z i) (f ∘ put i) A)
    (X:x<3^m) (C:f (put i x)=A) (Q:∀r:F,r≠0→cross m d r z i x=0):
    PartialPrefix 3 (m+1) (d+1) z f A:=by
  have E (w:ℕ) (W:w<3^(m+1)) (B₁:f w=A):(3:ℤ)^(d+1)∣z w-z (put i x):=by
    obtain ⟨l,y,Y,rfl⟩:=breakdown W
    by_cases V:l=i
    · subst l
      rw [dy H,pow_succ']
      exact mul_dvd_mul_left _ (K _ X C _ Y B₁)
    by_contra D₁
    obtain ⟨r,R,V₁⟩:=Halves.slope P V X Y C B₁ D₁
    exact (Hit.positive V Y V₁).ne (Q _ R).symm
  intro u U B₂ v V B₃
  simpa only [sub_sub_sub_cancel_right,Nat.cast_ofNat] using dvd_sub (E _ V B₃) (E _ U B₂)

theorem Hit.all (H:Lip 3 z) (L:l≠i) (Y:y<3^m) (C:f (put l y)=A)
    (K:PartialPrefix 3 m d (child z l) (f ∘ put l) A)
    (W:Hit d r z i x l y):groupSize 3 m (f ∘ put l) A≤cross m d r z i x:=by
  apply le_trans _ (single_mass _ _ _ _ _ _ l)
  unfold mass
  rw [←card_filter]
  apply card_le_card
  intro u U
  obtain ⟨V,E⟩:=mem_filter.mp U
  exact mem_filter.mpr ⟨V,L,band_slope H K le_rfl Y C W _ (mem_image_of_mem _ U)⟩

def toll (m d:ℕ) (z:ℕ→ℤ) (i:F) (x:ℕ) (l:F):ℕ:=
  mass 3 m d z i x 1 l + mass 3 m d z i x 2 l

theorem toll_le (T:Tint 3 (m+1) t z f)
    (X:x<3^m) (C:f (put i x)=A) (K:t<d) (l:F):
    toll m d z i x l≤groupSize 3 m (f ∘ put l) A:=by
  unfold toll mass groupSize
  rw [card_filter,←sum_add_distrib]
  apply sum_le_sum
  intro y Y
  have Z (r:F) (V:Hit d r z i x l y):(f ∘ put l) y=A:=
    Hit.color T X (mem_range.mp Y) C K V
  split
  next V=>
    rw [ite_eq_left (Z 1 V.2),ite_eq_right (by
      intro W
      exact (by decide:(1:F)≠2) (Hit.only V.1 V.2 W.2))]
  split
  next W=>rw [ite_eq_left (Z 2 W.2),zero_add]
  exact Nat.zero_le _

theorem toll_sum (m d:ℕ) (z:ℕ→ℤ) (i:F) (x:ℕ):
    cross m d 1 z i x + cross m d 2 z i x =
      toll m d z i x (i+1)+toll m d z i x (i-1):=by
  have W:(univ:Finset (ZMod 3))={i,i+1,i-1}:=by revert i;decide
  unfold cross
  rw [←sum_add_distrib,W,sum_insert (by
      have P:∀i:F,i∉({i+1,i-1}:Finset (ZMod 3)):=by decide
      exact P i),sum_insert (by
    have H:∀i:F,i+1≠i-1:=by decide
    simp [H i]),sum_singleton]
  have E (r:F):mass 3 m d z i x r i=0:=by simp [mass]
  change mass 3 m d z i x 1 i+mass 3 m d z i x 2 i+_=_
  rw [E,E,add_zero,zero_add]
  rfl
end Torus.Pencil.Arbor.Depth.BranchRay.Tips
