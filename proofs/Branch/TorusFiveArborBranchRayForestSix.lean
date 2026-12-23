import TorusFiveArborBranchRayForestFirst
namespace Torus.Pencil.Arbor.Depth.BranchRay.Forest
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

theorem lower_prefix (P:PartialPrefix 3 m d z f A) (L:j≤d):PartialPrefix 3 m j z f A:=
  fun x X E y Y D=>(pow_dvd_pow _ L).trans (P x X E y Y D)

theorem second9 (H:Feasible 3 2 10 z) (T:Tint 3 2 0 z f) (X:groupSize 3 2 f B=6)
    (U:∀d:ℕ,0<d→d<4→Roomy 2 d 2 z f B):
    PartialPrefix 3 2 4 z f B ∧ ∃x<3^2,f x=B ∧ 12≤need 2 3 4 z x:=by
  obtain ⟨i,S⟩:∃i:F,Solid 3 1 (f ∘ put i) B:=by
    obtain ⟨x,Y,K⟩:=Wave.present_iff.mpr (show 0<groupSize 3 2 f B by omega)
    obtain ⟨i,y,Y₁,rfl⟩:=breakdown Y
    exact ⟨i,((Canopy.blocks (k:=1) H.lip T B) i).solid Y₁ K⟩
  have P:¬Solid 3 2 f B:=fun N=>by have :=full_size N;omega
  have K:Silent 3 0 4 (child z i):=by
    apply spareChain (H.restrict i)
    intro d L
    by_cases D:d=0
    · subst d
      obtain ⟨l,I,y,Y,C⟩:=Peak.beyond_three P S
      exact (T.open_at H I Y C).fill S
    refine ⟨1,one_ne_zero,fun x V=>?_⟩
    exact lt_of_le_of_lt ((U d (by omega) L).down H.lip (v:=0) (by decide)
      i 1 one_ne_zero x V (S x V)) (by decide)
  have G:Gain 1 4 (child z i) (f ∘ put i) B:=
    ⟨fun x Y _ y Z _=>K.decide_more (by decide) (H.restrict i) 0 x Y y Z (by simp),fun _=>trivial⟩
  have V (d:ℕ) (D:0<d) (L:d≤4):PartialPrefix 3 2 d z f B:=by
    induction d,D using Nat.le_induction with
    | base=>exact agree_digit T B
    | succ d D ih=>
      apply Peak.gather H.lip (ih (by omega)) (lower_prefix G.share (by omega:d≤4))
      · rw [full_size S];decide
      rw [full_size S]
      exact fun r R x Y C=>lt_of_le_of_lt (U d D L r R x Y C) (by decide)
  obtain ⟨x,Y,C,F₁⟩:=Reserve.start (k:=0) (b:=3) (D:=4) (H.restrict i) G S
  have E:=V 4 (by decide) le_rfl
  have D:=Groups.price_step H.lip E (i:=i) Y C 3
  rw [full_size S,X] at D
  refine ⟨E,put i x,put_lt i Y,C,?_⟩
  norm_num [Reserve.penalty] at F₁ D
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Forest
