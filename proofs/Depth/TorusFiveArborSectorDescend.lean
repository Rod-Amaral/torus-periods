import TorusFiveArborSectorLiftSet
namespace Torus.Pencil.Arbor.Depth.Sector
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

variable {ρ I L α β:ZMod p} {φ:ℕ→ZMod p}

def Visible (p m:ℕ) [Fact p.Prime] (φ:ℕ→ZMod p) (I α:ZMod p):Prop:=
  ∀ρ:ZMod p,ρ≠0→∃ L:ZMod p,L≠I ∧ ∃y<p^m,α-φ (put L y)=ρ*(I-L)

theorem Visible.of_common (K:α≠β)
    (V:∀L:ZMod p,L≠I→∃y<p^m,φ (put L y)=β):
    Visible p m φ I α:=by
  intro ρ R
  let L:=I-(α-β)/ρ
  have P:L≠I:=by simp [L,div_ne_zero (sub_ne_zero.mpr K) R]
  obtain ⟨y,Y,T⟩:=V L P
  refine ⟨L,P,y,Y,?_⟩
  rw [T,show I-L=(α-β)/ρ from sub_sub_cancel _ _,mul_div_cancel₀ _ R]

theorem Shield.down (M:Shield p (m+1) (t+1) D z φ α)
    (H:Feasible p (m+1) n z) (T:Tint p (m+1) (t+1) z φ)
    (P:Visible p m φ I α):
    Shield p m t D (child z I) (φ ∘ put I) α:=by
  intro d K W ρ R x X C j J U S V
  have Z:U.image (put I)⊆range (p^(m+1)):=by
    intro w E
    obtain ⟨y,Y,rfl⟩:=mem_image.mp E
    exact mem_range.mpr (put_lt _ (mem_range.mp (S Y)))
  have F₁:∀w∈U.image (put I),(p:ℤ)^(j+1)∣(w:ℤ)-put I x ∧
      matchAt p d (j+1) ρ ((w:ℤ)-put I x) (z w-z (put I x)):=by
    intro w E
    obtain ⟨y,Y,rfl⟩:=mem_image.mp E
    exact transfer H.lip I (V y Y)
  rw [←card_image_of_injective U (put_injective I),
    show m-(j+1)=m+1-(j+1+1) by omega]
  by_cases L:d=t+1
  · subst d
    obtain ⟨l,Q,y,Y,B₁⟩:=P _ R
    obtain ⟨E,A₁⟩:=aim T X Y (I:=I) (L:=l) C rfl B₁ Q
    exact projection H.free (put_lt l Y) E R A₁ (by omega) (by omega) Z F₁
  exact M d (by omega) W ρ R _ (put_lt I X) C (j+1) (by omega) _ Z F₁
end Torus.Pencil.Arbor.Depth.Sector
