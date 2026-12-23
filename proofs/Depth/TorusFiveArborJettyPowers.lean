import TorusFiveArborJettyLocal
namespace Torus.Pencil.Arbor.Depth.Jetty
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

def slice (a:ℕ) (f:ℕ→F) (t:ℕ):ℕ→F:=fun x=>f (t+3^a*x)

theorem slice_zero (g:ℕ→F):slice 0 g 0=g:=by funext x;simp [slice]

theorem slice_step (a:ℕ) (f:ℕ→F) (i:F) (t:ℕ):
    slice (a+1) f (put i t)=slice a (f ∘ put i) t:=by
  funext x
  simp only [slice,put,Function.comp_apply,pow_succ]
  congr 1
  ring

def Varied (a:ℕ) (f:ℕ→F):Prop:=∀t<3^a,∀A:F,¬Solid 3 2 (slice a f t) A

theorem Varied.down (Q:Varied (a+1) f) (i:F):Varied a (f ∘ put i):=by
  intro t X A
  rw [←slice_step]
  exact Q _ (put_lt i X) A

theorem Varied.mixed (Q:Varied (a+1) f):Orchard.Mixed (a+2) f:=by
  induction a generalizing f with
  | zero=>
    intro i A S
    apply Q.down i 0 (by decide) A
    rwa [slice_zero]
  | succ a ih=>
    exact grown (fun i=>ih (Q.down i))

theorem Layer.six (G:Layer (a+2) (b+1) D z f) (W:Varied (a+1) f)
    (X:t<3^(a+1)) (A:F):groupSize 3 2 (slice (a+1) f t) A≤6:=by
  induction a generalizing b z f t with
  | zero=>
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    rw [slice_step,show u=0 by omega]
    rw [slice_zero]
    exact G.local_six W.mixed i A
  | succ a ih=>
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    rw [slice_step]
    have K:=G.down W.mixed i
    exact ih K (W.down i) U

theorem all_powers (H:Feasible 3 (a+3) (2*(a+3)+2) z)
    (T:Tint 3 (a+3) (a+2) z f) (W:Varied (a+1) f)
    (X:t<3^(a+1)) (A:F):groupSize 3 2 (slice (a+1) f t) A≤6:=
  (plant H T).six (a:=a) (b:=0) W X A

end Torus.Pencil.Arbor.Depth.Jetty
