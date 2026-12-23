import TorusFiveArborSectorBand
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

variable {ρ I L α:ZMod p} {φ:ℕ→ZMod p}

theorem collision (M:Shield p (m+1) t D z φ α) (H:Lip p z)
    (P:PartialPrefix p m D (child z I) (φ ∘ put I) α)
    (Z:PartialPrefix p m D (child z L) (φ ∘ put L) α)
    (K:t<d) (V:d<D) (Q:L≠I) (R:ρ≠0)
    (X:x<p^m) (Y:y<p^m) (C:φ (put I x)=α) (B₁:φ (put L y)=α)
    (W:matchAt p d 0 ρ ((put L y:ℤ)-put I x) (z (put L y)-z (put I x))):
    groupSize p m (φ ∘ put I) α+groupSize p m (φ ∘ put L) α≤p^m:=by
  rw [←band_card,←band_card,←card_union_of_disjoint (band_sep Q)]
  have U:=union_subset (band_subset (m:=m) (φ:=φ) I α) (band_subset (φ:=φ) L α)
  apply M d K V ρ R _ (put_lt I X) C 0 (Nat.zero_lt_succ _) _ U
  intro w E
  refine ⟨by simp,?_⟩
  rcases mem_union.mp E with E|E
  · exact band_slope H P V.le X C (by simp [matchAt]) _ E
  exact band_slope H Z V.le Y B₁ W _ E

theorem together (M:Shield 3 (m+1) t D z f A) (H:Lip 3 z)
    (Z:∀l:F,PartialPrefix 3 m D (child z l) (f ∘ put l) A)
    (P:PartialPrefix 3 (m+1) d z f A)
    (G:3^m<groupSize 3 m (f ∘ put i) A+groupSize 3 m (f ∘ put l) A)
    (K:t<d) (V:d<D) (X:x<3^m) (Y:y<3^m)
    (C:f (put i x)=A) (E:f (put l y)=A):
    (3:ℤ)^(d+1)∣z (put l y)-z (put i x):=by
  by_cases L:l=i
  · subst l
    rw [dy H,pow_succ']
    exact mul_dvd_mul_left _ ((pow_dvd_pow _ V.le).trans (Z i _ X C _ Y E))
  by_contra N
  obtain ⟨r,R,W⟩:=slope P L X Y C E N
  exact (not_le.mpr G) (collision M H (Z i) (Z l) K V L R X Y C E W)
end Torus.Pencil.Arbor.Depth.Sector
