import TorusFiveArborBranchRayPrismOrientation
namespace Torus.Pencil.Arbor.Depth.BranchRay.Prism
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
open Torus.Pencil.Arbor.Depth.BranchRay.Route
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {C:F}
variable {α₀ β₀ χ₀ : ℤ}


theorem compare (Q₁:Fits z x q α₀ i h) (Q₂:Fits z x q' α₀ l e):
    (↑(3:ℕ):ℤ)^2∣(q':ℤ)*(place l e-x)-(q:ℤ)*(place i h-x):=by
  have K:=Int.modEq_iff_dvd.mp ((Int.ModEq.symm Q₁).trans Q₂)
  rw [mul_assoc,mul_assoc,←mul_sub,show 2+3=3+2 by decide,pow_add] at K
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)^3≠0)).mp K

theorem midpoint (I:i≠l) (R:(q:F)≠0)
    (Q₁:Fits z x q α₀ i h) (Q₂:Fits z x q' α₀ l e)
    (V₁:Fits z x q β₀ l e) (V₂:Fits z x q' β₀ i h):
    (↑(3:ℕ):ℤ)^2∣((place i h:ℤ)+place l e-2*x):=by
  have L:=Nat.prime_iff_prime_int.mp (prime 3)
  have P₁:=compare Q₁ Q₂
  have P₂:=compare V₁ V₂
  have Q:(↑(3:ℕ):ℤ)^2∣(q':ℤ)+q:=by
    apply L.pow_dvd_of_dvd_mul_right 2 (show ¬(↑(3:ℕ):ℤ)∣(place l e:ℤ)-place i h by
      rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
        place_mod,place_mod]
      exact I)
    convert dvd_sub P₁ P₂ using 1
    ring
  have N:¬(↑(3:ℕ):ℤ)∣(q:ℤ):=by
    intro W
    exact R (by rw [ZMod.natCast_eq_zero_iff];exact_mod_cast W)
  apply L.pow_dvd_of_dvd_mul_right 2 N
  convert dvd_sub (dvd_mul_of_dvd_left Q ((place l e:ℤ)-x)) P₁ using 1
  ring

theorem balance (G:Scene z g A B C) (P:Value z g A α₀) (Q:Value z g B β₀)
    (a:F→F) (W:∀i:F,Row g i A B C (a i))
    (I:i≠l) (J:i≠h) (K:l≠h):
    (↑(3:ℕ):ℤ)^2∣((place l (a l):ℤ)+place h (a h)-2*place i (a i)):=by
  obtain ⟨x,X⟩:=exists_trio (show 0<matrix (g ∘ put i) 1 (a i) C from by rw [(W i).2.1];decide)
  obtain ⟨X₁,D,F₁,F₂⟩:=spots_mem X
  obtain ⟨q,R,V,U⟩:=direct G P Q X₁ D (F₁.trans_ne I) (F₁.trans_ne J) K (W l) (W h).1
  obtain ⟨p,_,V',U'⟩:=direct G P Q X₁ D (F₁.trans_ne J) (F₁.trans_ne I) K.symm (W h) (W l).1
  have T:=midpoint K R V V' U U'
  convert dvd_add T (dvd_mul_of_dvd_right F₂ (2:ℤ)) using 1
  ring

theorem inconsistent (G:Scene z g A B C) (a:F→F) (W:∀i:F,Row g i A B C (a i)):False:=by
  obtain ⟨_,P⟩:=G.value
  obtain ⟨_,Q⟩:=G.swap.value
  have L:=balance G P Q a W (i:=0) (l:=1) (h:=2) (by decide) (by decide) (by decide)
  have K:=balance G P Q a W (i:=1) (l:=0) (h:=2) (by decide) (by decide) (by decide)
  simp only [place_add,ZMod.val_zero,ZMod.val_one] at L K
  norm_num at L K
  omega

theorem fail (G:Scene z g A B C):False:=by
  rcases G.orient with ⟨a,W⟩|⟨a,W⟩
  · exact inconsistent G a W
  exact inconsistent G.swap a W

end Torus.Pencil.Arbor.Depth.BranchRay.Prism
