import TorusFiveArborBranchRayGlassNine
namespace Torus.Pencil.Arbor.Depth.BranchRay.Glass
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

theorem mixed (H:Feasible 3 3 n z) (T:Tint 3 3 1 z f)
    (J:∀u:F,0<groupSize 3 3 f u ∧ groupSize 3 3 f u<18):
    ¬ConstantClass 3 1 f:=by
  intro Z
  obtain ⟨i,x,X,Y⟩:=slice_down Z
  let A:=f (put i x)
  obtain ⟨B,C,U,V,K⟩:∃B C:F,A≠B ∧ A≠C ∧ B≠C:=
    ⟨A+1,A-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) A⟩
  have P:Solid 3 2 (f ∘ put i) A:=fun y Q=>Y _ Q (by simp)
  have D:matrix f 2 i A=9:=full_size P
  obtain ⟨l,h,I,N,L⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have E:=pair_bound H T I.symm L N U.symm K V
  have W:=pair_bound H T N.symm L.symm I U.symm K V
  have :=sum_total f 2 A I N L
  have :=sum_total f 2 B I N L
  have :=sum_total f 2 C I N L
  have :=total f 2 i U V K
  have :=total f 2 l U V K
  have :=total f 2 h U V K
  have :=J A
  have :=J B
  have :=J C
  norm_num only [Nat.reduceAdd,Nat.reducePow] at *
  by_cases L₁:0<matrix f 2 l B
  · have :=E L₁
    by_cases U₁:0<matrix f 2 h B
    · have :=W U₁;omega
    omega
  have W₁:=W (by omega)
  omega

theorem fifteen (H:Feasible 3 3 n z) (T:Tint 3 3 1 z f)
    (J:∀u:F,A≠u→groupSize 3 3 f u≤9):15≤groupSize 3 3 f A:=by
  by_contra! L
  have M (u:F):groupSize 3 3 f u≤14:=by
    by_cases D:A=u
    · subst u;omega
    exact (J _ D).trans (by decide)
  have W (u:F):0<groupSize 3 3 f u ∧ groupSize 3 3 f u<18:=by
    obtain ⟨v,w,U,V,K⟩:∃v w:F,u≠v ∧ u≠w ∧ v≠w:=
      ⟨u+1,u-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) u⟩
    have :=M u
    have :=M v
    have :=M w
    have :=label_total f 3 U V K
    by_cases D:A=v
    · subst v; have :=J _ K;omega
    have :=J _ D;omega
  have G:Plane 1 1 n z f:=⟨H,T,mixed H T W⟩
  have X:=G.table.1
  have E (u:F):groupSize 3 2 f u≤4:=by
    have :=M u
    rw [G.full] at this
    norm_num only [Nat.reduceAdd] at this
    omega
  have V (u:F) (Y:A≠u):groupSize 3 2 f u≤3:=by
    have :=J u Y
    rw [G.full] at this
    norm_num only [Nat.reduceAdd] at this
    omega
  have :=label_total f 2 (by decide:(0:F)≠1) (by decide:(0:F)≠2) (by decide)
  have :=E 0
  have :=E 1
  have :=E 2
  have D:groupSize 3 2 f 0+groupSize 3 2 f 1≤7 ∧
      groupSize 3 2 f 0+groupSize 3 2 f 2≤7 ∧ groupSize 3 2 f 1+groupSize 3 2 f 2≤7:=by
    rcases Torus.Pencil.Trio.cases3 A with rfl|rfl|rfl
    · have :=V 1 (by decide); have :=V 2 (by decide);omega
    · have :=V 0 (by decide); have :=V 2 (by decide);omega
    have :=V 0 (by decide); have :=V 1 (by decide);omega
  simp only [Matrix.label,Matrix.labels,List.mem_cons,List.not_mem_nil,or_false] at X
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Glass
