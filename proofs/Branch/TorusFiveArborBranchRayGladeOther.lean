import TorusFiveArborBranchRayGladeLimit
namespace Torus.Pencil.Arbor.Depth.BranchRay.Glade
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

theorem second (G:Window z f) (A:F) (L:∀B:F,A≠B→groupSize 3 5 f B≤81):False:=by
  obtain ⟨D,T⟩:=G.grid.island
  have E (B:F) (U:A≠B):D.win B=0:=by
    by_contra! R
    have :=T.above B (Nat.pos_of_ne_zero R)
    have W:=L B U
    rw [G.grid.full,T.model.count] at W
    norm_num only [Nat.reducePow,Nat.reduceAdd] at *
    omega
  obtain ⟨B,C,X,Y,Z⟩:∃B C:F,A≠B ∧ A≠C ∧ B≠C:=
    ⟨A+1,A-1,(show ∀A:F,A≠A+1 ∧ A≠A-1 ∧ A+1≠A-1 by decide) A⟩
  have U:=T.model.scale.solo Z X.symm Y.symm (E B X) (E C Y)
  have V:=T.model.count A
  rw [U,T.model.scale.one U,matrix_sum,sumcol] at V
  have :=G.bound 0 A
  have :=G.bound 1 A
  have :=G.bound 2 A
  omega

theorem solid27 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (O:OpenTips 4 g) (I:i≠l):
    ∃o h:F,Solid 3 3 (((f ∘ put l) ∘ put o) ∘ put h) A:=by
  have V:ConstantClass 5 3 (f ∘ put l):=by
    by_contra N
    have E:Window (child z l) (f ∘ put l):=
      ⟨⟨H.restrict l,T.down H.lip l,N⟩,((Forge.top H T).down l).budget⟩
    exact second E A (fun _ U=>Glade.limit H T S Q O I U)
  obtain ⟨o,D⟩:=slice_down (Forest.promote H T V)
  obtain ⟨h,x,_,E⟩:=slice_down D
  let B:=f (put l (put o (put h x)))
  have P:Solid 3 3 (((f ∘ put l) ∘ put o) ∘ put h) B:=fun y Y=>E y Y (by simp)
  have Y:Solid 3 3 (((f ∘ put i) ∘ put o) ∘ put h) A:=fun y Y=>S _ (put_lt o (put_lt h Y))
  rw [Gulf.same729 H T Y P]
  exact ⟨o,h,P⟩

theorem total549 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (O:OpenTips 4 g):549≤groupSize 3 6 f A:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  obtain ⟨_,_,P⟩:=Glade.solid27 H T S Q O I
  obtain ⟨_,_,V⟩:=Glade.solid27 H T S Q O J
  have D:153≤matrix f 5 l A:=over153 ((Forge.top H T).down l) P
  have E:153≤matrix f 5 h A:=over153 ((Forge.top H T).down h) V
  have L:matrix f 5 i A=243:=full_size S
  rw [sum_total _ _ _ I J K,L]
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Glade
