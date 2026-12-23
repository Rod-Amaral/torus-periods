import TorusFiveArborOrchardFee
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

structure Seven (z:ℕ→ℤ) (f:ℕ→F) (A i l:F):Prop where
  tree:Stand 2 4 z f
  nine:Stand 1 5 (child z i) (f ∘ put i)
  full:Solid 3 1 ((f ∘ put i) ∘ put l) A
  size:groupSize 3 2 (f ∘ put i) A=7
  total:groupSize 3 3 f A=13
  ready:PartialPrefix 3 2 3 (child z i) (f ∘ put i) A

theorem Stand.seven (G:Stand 2 4 z f) (W:Mixed 2 f)
    (Q:7≤matrix f 2 i A):∃l:F,Seven z f A i l:=by
  obtain ⟨J,E,K,_,L,V⟩:=G.remains W Q
  have P:Peak.Both (matrix f 2) i A:=by
    simp only [Matrix.rays,rotate,zero_add,add_zero,←add_sub_assoc] at L V
    unfold Peak.Both Matrix.rays
    omega
  simp only [rotate,add_zero] at J E K
  have D:groupSize 3 3 f A=13:=by
    rw [row_sum (i:=i) 2 f A (by decide:(0:F)≠1),
      show i-1=i+2 from (show ∀v:F,v-1=v+2 by decide) i]
    unfold matrix at J E K
    omega
  obtain ⟨l,H,_⟩:=Canopy.fullest 1 (f ∘ put i) A
  norm_num only [Nat.reduceAdd] at H
  have B:3≤groupSize 3 1 ((f ∘ put i) ∘ put l) A:=by unfold matrix at J;omega
  exact ⟨l,G,G.down W i,Groups.enough B,J,D,(G.burden W B P).1⟩

theorem Seven.one (G:Seven z f A i l) (j:F):1≤groupSize 3 1 ((f ∘ put i) ∘ put j) A:=by
  have V:=G.size
  rw [row_sum (i:=j) 1 _ A (by decide:(0:F)≠1)] at V
  have :=away_sum 3 1 ((f ∘ put i) ∘ put (j+1)) A
  have :=away_sum 3 1 ((f ∘ put i) ∘ put (j-1)) A
  omega

theorem Seven.lower (G:Seven z f A i l) (Q:Gain 1 d (child (child z i) l)
    ((f ∘ put i) ∘ put l) A) (D:b+d=7):
    ∃x<3^1,f (put i (put l x))=A ∧ 3≤need 1 b d (child (child z i) l) x:=by
  have H:=G.nine.good.restrict l
  obtain ⟨x,X,C,Y⟩:=Reserve.start (k:=0) (b:=b) (D:=d) (by rw [D];exact H) Q G.full
  norm_num [penalty] at Y
  exact ⟨x,X,C,by omega⟩

theorem Seven.gain (G:Seven z f A i l) (D:d≤6):Gain 1 d (child (child z i) l)
    ((f ∘ put i) ∘ put l) A:=G.nine.six (by rw [G.size];decide) (full_size G.full).ge D

end Torus.Pencil.Arbor.Depth.Orchard
