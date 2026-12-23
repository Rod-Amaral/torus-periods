import TorusFiveArborOrchardBlock
namespace Torus.Pencil.Arbor.Depth.Orchard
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

def triples:List ℕ:=[0,1,2,3,100,101,102,200,201,300,10000,10001,10002,10100,10101,10200,20000,20001,20100,30000]

def total (v:F→ℕ):ℕ:=v 0+v 1+v 2

abbrev Situation (M:F→F→ℕ):Prop:=
  total (fun i=>total (M i))=7 →
  (∃i:F,total (M i)=3 ∧ ∃u:F,2≤M i u) →
  (∀r:F,Confluence.peak M r≤3) →
  total (Confluence.peak M)≤7 →
  (∀i u:F,2≤M i u →
    ∃r:F,Matrix.rays M i u r=0 ∧ Confluence.peak M (r+1)+Confluence.peak M (r-1)≤4) → False

set_option synthInstance.maxSize 23000
set_option maxHeartbeats 72000000
set_option maxRecDepth 11000

theorem finite_end:∀a∈triples,∀b∈triples,∀c∈triples,
    Situation (Survey.sample a b c):=by decide +kernel

theorem small3:∀a∈List.range 4,∀b∈List.range 4,∀c∈List.range 4,a+b+c≤3 →
    10000*a+100*b+c∈triples:=by decide +kernel

theorem decode3 (M:F→ℕ) (Q:total M≤3) (j:F):Zebra.entry (Zebra.code M) j=M j:=by
  unfold total at Q
  have K:(10000*M 0+100*M 1+M 2)/100=100*M 0+M 1:=by omega
  rcases Torus.Pencil.Trio.cases3 j with rfl|rfl|rfl <;>
    simp [Zebra.code,Zebra.entry,K,show (2:F)≠0 by decide,show (2:F)≠1 by decide] <;>omega

theorem endpoint (K:∀i:F,total (M i)≤3):Situation M:=by
  have E:Survey.sample (Zebra.code (M 0)) (Zebra.code (M 1)) (Zebra.code (M 2))=M:=by
    funext j u
    rcases Torus.Pencil.Trio.cases3 j with rfl|rfl|rfl <;>
      simp [Survey.sample,decode3 _ (K _),show (2:F)≠0 by decide,show (2:F)≠1 by decide]
  have C (i:F):Zebra.code (M i)∈triples:=by
    have :=K i
    unfold total at this
    exact small3 _ (List.mem_range.mpr (by omega:M i 0<4)) _
      (List.mem_range.mpr (by omega:M i 1<4)) _ (List.mem_range.mpr (by omega:M i 2<4)) this
  have W:=finite_end _ (C 0) _ (C 1) _ (C 2)
  rwa [E] at W

end Torus.Pencil.Arbor.Depth.Orchard
