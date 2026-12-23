import TorusFiveArborPillarNine
namespace Torus.Pencil.Arbor.Depth.Pillar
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
open Torus.Pencil.Arbor.Depth.Spire
open Torus.Pencil.Arbor.Depth.Chord
variable {U₁ U₂ U₃ : Finset ℕ} {a₀ b₀ p₀:F}
set_option synthInstance.maxSize 20000
set_option maxHeartbeats 32000000
open Torus.Pencil.Arbor.Depth.Caravan

theorem top (G:Band 1 6 z f A B)
    (Q:14≤groupSize 3 3 f A) (M:∀R:ℕ,groupSize 3 3 f A<3*R→localTight 2 R z f A):
    ∃e:F,5≤groupSize 3 2 (f ∘ put e) A ∧
      (16≤groupSize 3 3 f A→6≤groupSize 3 2 (f ∘ put e) A) ∧
      PartialPrefix 3 3 5 z f A ∧
      ∃x<3^2,f (put e x)=A ∧ 7≤need 2 2 5 (child z e) x:=by
  obtain ⟨e,_,W⟩:=exists_max_image (univ:Finset (ZMod 3))
    (fun h=>groupSize 3 2 (f ∘ put h) A) univ_nonempty
  have E (l:F):groupSize 3 2 (f ∘ put l) A≤groupSize 3 2 (f ∘ put e) A:=W _ (mem_univ l)
  have V (l:F):groupSize 3 3 f A≤groupSize 3 2 (f ∘ put l) A+
      2*groupSize 3 2 (f ∘ put e) A:=by
    rw [row_sum (i:=l) 2 f A (by decide:(0:F)≠1)]
    have :=E (l+1)
    have :=E (l-1)
    omega
  have U:=V e
  have J (l:F) (P:groupSize 3 2 (f ∘ put l) A=groupSize 3 2 (f ∘ put e) A):=
    nine_five (G.down l).toNode (by omega) (G.down l).upper (by
      intro L
      exact shrink G.toNode (M 6 (by omega)) le_rfl (fun h=>by have :=E h;norm_num;omega) l)
  refine ⟨e,by omega,by omega,?_,(J e rfl).2⟩
  by_cases L:groupSize 3 3 f A<3*groupSize 3 2 (f ∘ put e) A
  · exact (M _ L).dominate G.good.lip G.tint (by decide) (J e rfl).1 le_rfl (by omega)
  apply join_five G.toNode (by decide)
  · intro l;have :=V l;norm_num;omega
  intro l
  exact (J l (by have :=V l;have :=E l;omega)).1


def Short (f:ℕ→F) (A:F) (q:ℕ):Prop:=∀i l:F,matrix (f ∘ put i) 3 l A≤q

theorem Short.high (K:Short f A q) (i:F):matrix f 4 i A≤3*q:=by
  change groupSize 3 4 (f ∘ put i) A≤_
  rw [matrix_sum,sumcol]
  have :=K i 0
  have :=K i 1
  have :=K i 2
  omega

theorem Short.low (K:Short f B q) (G:Band 3 6 z f A B) (i:F):
    81≤matrix f 4 i A + 3*q:=by
  have P:matrix f 4 i A+matrix f 4 i B=81:=(G.binary.down i).total G.ne
  have :=K.high i
  omega

theorem cap_local (G:Band 3 6 z f A B) (V:∀i:F,matrix f 4 i A<3*q) (i:F):
    localTight 3 q (child z i) (f ∘ put i) A:=
  shrink G.toNode (R:=0) (by intro d K W;omega) (Nat.zero_le _) V i

theorem lift_local (G:Band 3 6 z f A B) (K:Short f A q) (Q:q<3*R) (i l:F):
    localTight 2 R (child (child z i) l) ((f ∘ put i) ∘ put l) A:=
  shrink (G.down i).toNode (cap_local (q:=3*R) G (fun h=>by have:=K.high h;omega) i)
    le_rfl (fun h=>(K i h).trans_lt Q) l

end Torus.Pencil.Arbor.Depth.Pillar
