import TorusFiveArborBranchRayGaleShares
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

theorem Panel.live (G:Panel 5 4 13 z f A B)
    (K:∀i:F,matrix f 4 i A=k) (L:∀j:F,matrix (f ∘ put i) 3 j A≤q)
    (P:14≤q) (Y:matrix (f ∘ put i) 3 h A=q):
    PartialPrefix 3 3 5 (localz z i h) (localf f i h) A:=by
  apply ((G.down i).down h).shares (P.trans_eq Y.symm) (by decide)
  intro Q
  have E:k≤3*q:=by
    rw [←K i]
    unfold matrix
    rw [sizes,sum3]
    have :=L 0
    have :=L 1
    have :=L 2
    unfold matrix at *
    omega
  have V:Limit 5 4 54 z f A:=fun _ U W=>by omega
  unfold matrix at Y L K
  have M:=V.down G (q:=18) (by decide) (fun l=>by rw [K l];omega) i
  exact M.down (G.down i) (by decide) (fun l=>by have :=L l;norm_num only [Nat.reduceAdd] at *;omega) h

theorem Panel.eq_three (_G:Panel 5 4 13 z f A B)
    (K:∀i:F,matrix f 4 i A=k) (L:∀j:F,matrix (f ∘ put i) 3 j A≤q)
    (N:3*q≤k) (j:F):matrix (f ∘ put i) 3 j A=q:=by
  rw [←K i] at N
  unfold matrix at N
  rw [row_sum (i:=j) 3 (f ∘ put i) A zero_ne_one] at N
  have :=L j
  have :=L (j+1)
  have :=L (j-1)
  unfold matrix at *
  omega

theorem Panel.align (G:Panel 5 4 13 z f A B)
    (K:∀i:F,matrix f 4 i A=k) (L:∀j:F,matrix (f ∘ put i) 3 j A≤q)
    (P:14≤q) (Y:matrix (f ∘ put i) 3 h A=q):
    PartialPrefix 3 4 5 (child z i) (f ∘ put i) A:=by
  have H:=G.down i
  by_cases N:3*q≤k
  · have J (e:F):14≤groupSize 3 3 ((f ∘ put i) ∘ put e) A:=
      P.trans_eq (G.eq_three K L N e).symm
    have M:3^3<groupSize 3 4 (f ∘ put i) A:=by
      change 3^3<matrix f 4 i A
      rw [K]
      omega
    have W:=(H.shelter M).rich (by decide)
    obtain ⟨y,Y,C⟩:=(H.mixed.down 0).find
    exact stitch W H.good.lip H.tint (fun h=>G.live K L P (G.eq_three K L N h))
      (fun h _=>H.complete_star J 0 h) Y C (by decide)
  have V:Limit 5 4 (3*q) z f A:=fun _ U W=>by omega
  have M:=V.down G (q:=q) le_rfl (fun l=>by change matrix f 4 l A<_;rw [K l];omega) i
  exact M.dominate H.good.lip H.tint (by decide) (G.live K L P Y) Y.ge (by omega)

end Torus.Pencil.Arbor.Depth.BranchRay.Gale
