import TorusFiveArborLindenMeet
namespace Torus.Pencil.Arbor.Depth.Linden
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
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Fibre
open Torus.Pencil.Arbor.Depth.Wave
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.Pillar
variable {C₀ C₁ : F}
open Torus.Pencil.Arbor.Depth.Cypress

theorem combined (G:Wing z f) (R:r≠0) (Z:∀x<3^5,f x=A→load 5 3 r z x=0)
    (J:∀j:F,0<Matrix.matrix f 4 j A)
    (X:x<3^4) (C:f (put i x)=A) (V:h≠0) (W:27≤load 4 3 h (child z i) x):
    PartialPrefix 3 5 4 z f A:=by
  have P:PartialPrefix 3 5 3 z f A:=by
    intro x X C y Y D
    exact (G.tint.diff X Y).mp (C.trans D.symm)
  have T:=transfer G.good.lip P (k:=1) J (ρ:=r)
    (by intro u U B;rw [Z u U B];decide) i
  have L (s:F) (S:s≠0):cross 4 3 s z i x=0:=by
    have Q:=Z _ (put_lt i X) C
    rw [load_step G.good.lip] at Q
    have D:r≠h:=by
      intro N
      subst h
      omega
    rcases (show ∀A B C D:F,A ≠ B → C ≠ A → C ≠ B → D ≠ A → D=B ∨ D=C by decide) 0 r h s R.symm V D.symm S with E|E
    · subst s;omega
    subst s
    have K:=load_any (d:=3) G.good.free (put_lt i X) V
    rw [load_step G.good.lip] at K
    norm_num only [Nat.reducePow,Nat.reduceAdd] at K
    omega
  have U (y:ℕ) (Y:y<3^5) (D:f y=A):(3:ℤ)^4∣z y-z (put i x):=by
    obtain ⟨l,u,K,rfl⟩:=breakdown Y
    by_cases M:l=i
    · subst l
      rw [dy G.good.lip,pow_succ']
      exact mul_dvd_mul_left _ (T x X C u K D)
    have E:=P _ (put_lt i X) C _ Y D
    apply equal_tint (p:=3) (m:=3) E
    by_contra N
    have B:=div_ne_zero (sub_ne_zero.mpr N) (sub_ne_zero.mpr M)
    exact no_match M K (L _ B) (match_digit E (div_mul_cancel₀ _ (sub_ne_zero.mpr M)).symm)
  intro x X M y Y D
  simpa only [sub_sub_sub_cancel_right,Nat.cast_ofNat] using dvd_sub (U y Y D) (U x X M)

end Torus.Pencil.Arbor.Depth.Linden
