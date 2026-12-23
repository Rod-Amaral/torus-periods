import TorusFiveArborJettyPowers
namespace Torus.Pencil.Arbor.Depth.Spire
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
open Torus.Pencil.Arbor.Depth.Sheaf
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.Survey
open Torus.Pencil.Arbor.Depth.Screen
open Torus.Pencil.Arbor.Depth.BranchRay.Vale
open Torus.Pencil.Arbor.Depth.BranchRay.Prism
open Zebra (pocket pocket_info pocket_size track)
variable {C₀: F} {j₀ D₀ : ℕ}
open Torus.Pencil.Arbor.Depth.Confluence
variable {C₁:F} {k₁ k₂:ℕ}

variable {E:F→ℕ}
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Jetty
variable {N₀ T₀ K₀ B₀:ℕ}

structure Pressure (m D c:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop where
  agree:PartialPrefix 3 m D z f A
  high:∃x<3^m,f x=A ∧ c≤need m 1 D z x

theorem tail_charge {d₁:ℕ} (H:D+d₁=d+b) (J:d≤D) (m x:ℕ) (z:ℕ→ℤ):
    need m d₁ D z x≤need m b d z x:=by
  induction b generalizing d with
  | zero=>
    rw [show d₁=0 by omega,show d=D by omega]
  | succ b ih=>
    by_cases V:d=D
    · rw [V,show d₁=b+1 by omega]
    have K:=ih (d:=d+1) (by omega) (by omega)
    rw [flow_parts]
    omega

theorem limit (G:Layer m b D z f) (X:x<3^(m+1)) (K:m<d) (V:d+q=D+1):
    need (m+1) q d z x≤5*3^m:=by
  have :=G.join
  exact (tail_charge (d₁:=q) (b:=b) (D:=d) (by omega) K _ _ _).trans (G.budget.three X)

def MarginAt (m D:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∀d:ℕ,m<d → d<D → ∀r:F,r≠0 → ∀x<3^(m+1),f x=A → load (m+1) d r z x<3^m

theorem step_margin (G:Layer (m+1) b D z f) (P:MarginAt (m+1) D z f A)
    (Q:Peak.Both (matrix f (m+1)) i A):MarginAt m D (child z i) (f ∘ put i) A:=by
  intro d K W r R x X C
  have J:3*load (m+1) d r (child z i) x<3^(m+1):=by
    by_cases U:d=m+1
    · subst d
      have :=Peak.limit G.good G.tint R (i:=i) (A:=A) X C
      have :=Peak.positive Q R
      omega
    have :=P d (by omega) W r R _ (put_lt i X) C
    rw [load_step G.good.lip] at this
    omega
  rw [pow_succ'] at J
  omega

end Torus.Pencil.Arbor.Depth.Spire
