import TorusFiveArborBranchRayInletPatch
namespace Torus.Pencil.Arbor.Depth.BranchRay.Inlet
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
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Gale
open Torus.Pencil.Arbor.Depth.BranchRay.Guyot
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.BranchRay.Harbor
open Torus.Pencil.Arbor.Depth.BranchRay.Haven
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Horizon

theorem Patch.triple (G:Patch z g r) (i h A:F) (Q:3≤matrix (g ∘ put i) 1 h A):groupSize 3 2 (g ∘ put i) A≤3:=by
  have S:Solid 3 1 ((g ∘ put i) ∘ put h) A:=Groups.enough Q
  have H:=G.good.restrict i
  have T:=G.color.down G.good.lip i
  have V:=H.restrict h
  have P:Prefix 3 1 2 (child (child z i) h):=
    fun x X y Y=>((T.down H.lip h).diff X Y).mp ((S _ X).trans (S _ Y).symm)
  obtain ⟨l,L,w,W,C⟩:=Peak.beyond_three (G.mixed i A) S
  have Z:=Peak.mono V P ((T.open_at H L W C).fill S)
  obtain ⟨y,Y,U⟩:=Peak.triple V Z (Peak.drop_room H.lip (Peak.drop_room G.good.lip G.room i) h)
  have D:=Forge.ignore_cross H.lip 1 y 3 4 h
  have E:=Groups.price_step G.good.lip (agree_digit G.color A) (i:=i) (put_lt h Y) (S _ Y) 3
  have K:=G.low _ (put_lt i (put_lt h Y))
  have I:0<matrix g 2 i A:=Wave.present_iff.mp ⟨_,put_lt h Y,S _ Y⟩
  have B:=G.twice I
  have M:groupSize 3 3 g A≤matrix g 2 i A+6:=by
    unfold matrix
    norm_num only [Nat.reducePow,Nat.reduceAdd] at *
    omega
  have J:PartialPrefix 3 2 4 (child z i) (g ∘ put i) A:=by
    apply Peak.gather H.lip (agree_digit T A) (i:=h) (fun _ X _ _ Y _=>Z _ X _ Y)
      (by rw [full_size S];decide)
    rw [full_size S]
    exact fun s R _ X C=>G.close M s R X C
  have L₁:=Groups.price_step H.lip J (i:=h) Y (S _ Y) 3
  rw [full_size S] at L₁
  unfold matrix at *
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  omega

theorem Patch.rows (G:Patch z g r) (i:F):
    Matrix.label (matrix g 2 i)∈Matrix.labels ∧
    (∀j u:F,matrix (g ∘ put i) 1 j u≤2) ∧
    (∀u:F,4≤matrix g 2 i u → ∃j:F,matrix (g ∘ put i) 1 j u=2 ∧ Both (matrix (g ∘ put i) 1) j u):=
  Peak.table (G.good.restrict i) (G.color.down G.good.lip i) (G.triple i)
end Torus.Pencil.Arbor.Depth.BranchRay.Inlet
