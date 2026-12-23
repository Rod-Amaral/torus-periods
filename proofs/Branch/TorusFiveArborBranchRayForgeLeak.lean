import TorusFiveArborBranchRayForgeMass
namespace Torus.Pencil.Arbor.Depth.BranchRay.Forge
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

theorem one_more (G:Cup 2 4 2 7 z f)
    (K:l≠h) (V:¬Solid 3 3 (f ∘ put h) A) (P:¬Solid 3 3 (f ∘ put l) A)
    (S:Solid 3 2 ((f ∘ put l) ∘ put o) A) (Q:Quiet 3 2 (localz z l o)):
    Silent 3 1 3 (localz z l o):=by
  have H:=G.good.restrict l
  have E:Beyond 3 3 f l A:=by
    unfold Solid at V
    push Not at V
    obtain ⟨x,X,D⟩:=V
    exact ⟨h,K.symm,x,X,D⟩
  have Y:Beyond 3 2 (f ∘ put l) o A:=by
    unfold Solid at P
    push Not at P
    obtain ⟨x,X,D⟩:=P
    obtain ⟨u,w,Z,rfl⟩:=breakdown X
    exact ⟨u,fun M=>by subst u;exact D (S _ Z),w,Z,D⟩
  have O:OpenLevels 3 3 2 3 z f A:=fun _ U V=>by omega
  have L:=(O.step G.good G.tint E).step H (G.tint.down G.good.lip l) Y
  apply spareChain (H.restrict o)
  intro d K
  by_cases J:d=0
  · subst d
    refine ⟨1,one_ne_zero,fun x X=>?_⟩
    rw [Q _ X 1 (mem_units.mpr one_ne_zero)]
    decide
  exact (L _ (by omega) K).fill S

theorem ignore_cross (H:Lip 3 z) (m x b d:ℕ) (i:F):
    3*need m b d (child z i) x≤need (m+1) b d z (put i x):=by
  have K:=Flow.late H i m x b d
  rw [Flow.need_three,Flow.need_three] at K
  omega

theorem leak (G:Cup 2 4 2 7 z f)
    (I:i≠l) (J:i≠h) (K:l≠h)
    (Z:Solid 3 3 (f ∘ put i) A) (V:¬Solid 3 3 (f ∘ put h) A)
    (P:¬Solid 3 3 (f ∘ put l) A) (U:10≤matrix f 3 h A)
    (S:Solid 3 2 ((f ∘ put l) ∘ put o) A):¬Quiet 3 2 (localz z l o):=by
  intro Q
  have H:=G.good.restrict l
  have D:=one_more G K V P S Q
  have Y:Gain 2 3 (localz z l o) (localf f l o) A:=
    gain_of_silent (H.restrict o) D
  obtain ⟨x,X,E,F₁⟩:=Reserve.start (k:=1) (b:=4) (D:=3) (H.restrict o) Y S
  have L:=ignore_cross H.lip 2 x 4 3 o
  have R:=Groups.price_step G.good.lip (agree_digit G.tint A) (i:=l) (put_lt o X) E 4
  have M:=G.budget.three (put_lt l (put_lt o X))
  rw [sum_total _ _ _ I J K] at R
  have N:matrix f 3 i A=27:=full_size Z
  unfold matrix at *
  norm_num only [Reserve.penalty,ite_true,ite_false,Nat.reduceAdd,Nat.reducePow,localz] at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Forge
