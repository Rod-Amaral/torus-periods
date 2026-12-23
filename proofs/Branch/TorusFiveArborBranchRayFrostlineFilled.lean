import TorusFiveArborBranchRayFrostlineSingle
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frostline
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}

theorem filled (G:Layer 2 4 6 z f) (Q:PartialPrefix 3 2 3 (child z i) (f ∘ put i) A)
    (K:5≤matrix f 2 i A) (R:r≠0)
    (U:∀x<3^3,f x=A → load 3 3 r z x≤3) (X:x<3^2) (C:f (put i x)=A)
    (L:3≤load 2 3 (-r) (child z i) x):PartialPrefix 3 3 4 z f A:=by
  let a:=tint 3 3 z (put i x)
  have P:=agree_digit G.tint A
  have E:Fixed 2 3 z f A i a:=pin G.good.lip P Q X C
  have T (u:ℕ) (Y:u<3^3) (D:f u=A):tint 3 3 z u=a:=by
    obtain ⟨l,y,Y₁,rfl⟩:=breakdown Y
    by_cases I:l=i
    · subst l;exact E _ Y₁ D
    let b:=tint 3 3 z (put l y)
    by_contra N
    have V:b=a+r*(l-i) ∨ b=a+(-r)*(l-i):=
      (show ∀a b r l i:F,r≠0 → l≠i → b≠a → b=a+r*(l-i) ∨ b=a+(-r)*(l-i) by decide +kernel)
        a b r l i R I N
    rcases V with V|V
    · have X₁:=E.hit G.good.lip P I Y₁ D (C:=b) rfl (r:=r) (by rw [V];ring)
      have :=X₁.trans (U _ Y D)
      omega
    obtain ⟨h,J,H⟩:=Torus.Pencil.Trio.other I
    have Z:=Orchard.cross_bins P X C (B:=a) rfl (-r)
    rw [rays_ext _ (Ne.symm I) J.symm H.symm] at Z
    have V₁:=Orchard.bin_positive Y₁ D (g:=tint 3 3 z) (B:=a+(-r)*(l-i)) V
    have M:=load_any G.good.free (d:=3) (put_lt i X) (neg_ne_zero.mpr R)
    rw [load_step G.good.lip] at M
    norm_num only [Nat.reducePow,Nat.reduceAdd] at M Z
    omega
  intro u Y D v Z J
  exact equal_tint (P _ Y D _ Z J) ((T _ Z J).trans (T _ Y D).symm)

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
