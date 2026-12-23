import TorusFiveArborBranchRayGaleLevel
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gale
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

theorem Panel.price (G:Panel 5 4 13 z f A B)
    (O:OpenTips 4 f) (K:∀i:F,matrix f 4 i A=k) (L:∀j:F,matrix (f ∘ put i) 3 j A≤q)
    (P:14≤q) (Y:matrix (f ∘ put i) 3 h A=q):
    ∃x<3^5,f x=A ∧ 5*k+6*q+135≤need 5 2 5 z x:=by
  have E:=G.align K L P Y
  have F₁:=G.live K L P Y
  have U:=(G.down i).down h
  obtain ⟨o,J,_⟩:=U.peak9 (P.trans_eq Y.symm)
  have D:=(U.down o).nine (by decide) (by omega)
  obtain ⟨x,X,C,V⟩:=price_seven (b:=2) (U.down o).good (((O.down i).down h).down o) D J
  have W:groupSize 3 2 (localf f i h ∘ put o) A≤6:=(((O.down i).down h).down o).bound A
  have R:=Groups.price_step U.good.lip F₁ (i:=o) X C 2
  have Z:=Groups.price_step (G.down i).good.lip E (i:=h) (put_lt o X) C 2
  have H:=Groups.price_step G.good.lip (agree_digit G.tint A) (i:=i) (put_lt h (put_lt o X)) C 2
  have M:groupSize 3 5 f A=3*k:=by
    rw [matrix_sum f 4,sumcol,K,K,K]
    omega
  have N:=K i
  refine ⟨_,put_lt i (put_lt h (put_lt o X)),C,?_⟩
  simp only [matrix,localf,localz] at *
  norm_num only [Nat.reduceAdd] at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Gale
