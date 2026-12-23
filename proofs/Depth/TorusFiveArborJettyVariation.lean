import TorusFiveArborJettyPair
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

theorem signs (H:Feasible 3 1 n z) (S:Solid 3 1 f A) (Q:Prefix 3 1 d z)
    (V:¬Prefix 3 1 (d+1) z):FullSigns 0 d z f A:=by
  intro r R
  by_contra! L
  have Z:Silent 3 0 (d+1) z:=by
    apply prefixSilent H Q R
    intro x X
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (L _ X (S _ X)))
  apply V
  intro x X y Y
  exact Z.decide_more (by decide) H 0 x X y Y (by simp)

theorem signs_toll (F₁:FullSigns 1 d z f A) (P:PartialPrefix 3 2 d z f A)
    (X:x<3^2) (C:f x=A) (R:r≠0):3≤Flow.toll 3 2 z x d r:=by
  obtain ⟨y,Y,U,E⟩:=F₁ r R
  exact E.trans (toll_ge Y (P _ X C _ Y U) _)

theorem last_flat (H:Feasible 3 2 (2+(d+1)) z) (P:PartialPrefix 3 2 d z f A)
    (S:Solid 3 1 (f ∘ put i) A) (Q:Prefix 3 1 d (child z i)):
    groupSize 3 2 f A=3 ∧ ∃x<3^1,9≤need 2 0 d z (put i x):=by
  have R:Gain 1 d (child z i) (f ∘ put i) A:=⟨fun _ X _ _ Y _=>Q _ X _ Y,fun _=>trivial⟩
  have L:Feasible 3 1 (1+(0+d+1)) (child z i):=by
    have :=H.restrict i
    rw [show 1+(0+d+1)=2+d by omega]
    exact this
  obtain ⟨x,X,C,V⟩:=Reserve.start (k:=0) (b:=0) (D:=d) L R S
  have W:=price_step H.lip P (i:=i) X C 0
  rw [full_size S] at W
  have Y:=Flow.upper (b:=0) (D:=d) H (by omega) (put_lt i X)
  rw [Flow.need_three] at Y
  have U:=row_sum (i:=i) 1 f A zero_ne_one
  rw [full_size S] at U
  norm_num [penalty] at V W U Y
  exact ⟨by omega,x,X,by omega⟩

end Torus.Pencil.Arbor.Depth.Jetty
