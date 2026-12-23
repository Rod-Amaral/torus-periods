import TorusFiveArborBranchRayPrismPair
namespace Torus.Pencil.Arbor.Depth.BranchRay.Prism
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
open Torus.Pencil.Arbor.Depth.BranchRay.Route
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {C:F}
variable {α₀ β₀ χ₀ : ℤ}


theorem overflow (G:Scene z g A B C) (P:Value z g A α₀) (Q:Value z g B β₀)
    (X:x<3^3) (N:(x:F)≠i) (L:(x:F)≠l) (I:i≠l)
    (U:matrix (g ∘ put i) 1 h A=2) (V:matrix (g ∘ put l) 1 e B=2)
    (R:(q:F)≠0) (Y:Fits z x q α₀ i h) (W:Fits z x q β₀ l e):False:=by
  let S:=spots g A i h ∪ spots g B l e
  have K:S.card≤3:=by
    apply Chord.slots (a:=1) (d:=3) G.basin.good X R
    intro w M
    rcases mem_union.mp M with D|D
    · exact ⟨(spots_mem D).1,edge (by rw [(spots_mem D).2.2.1];exact N),Prism.shade P D Y⟩
    exact ⟨(spots_mem D).1,edge (by rw [(spots_mem D).2.2.1];exact L),Prism.shade Q D W⟩
  rw [card_union_of_disjoint (separate I),spots_card,spots_card,U,V] at K
  omega

theorem clause (G:Scene z g A B C) (P:Value z g A α₀)
    (X:x<3^3) (C₀:g x=C) (E:A-C=(q:F)*(i-(x:F))):
    fits 3 1 3 q ((i.val:ℤ)-x) (α₀-z x):=by
  have K:0<groupSize 3 2 (g ∘ put i) A:=by
    change 0<matrix g 2 i A;rw [(G.count i).1];decide
  obtain ⟨u,U⟩:=card_pos.mp K
  obtain ⟨U,D⟩:=mem_filter.mp U
  have Z:=put_lt i (mem_range.mp U)
  have V:=G.basin.color _ X _ Z
  change g (put i u)=A at D
  rw [D,C₀] at V
  have W:Int.ModEq ((↑(3:ℕ):ℤ)^4) (z (put i u)) α₀:=
    Int.ModEq.of_dvd (pow_dvd_pow _ (by decide:4≤5)) (P _ Z D)
  apply (W.symm.sub_right (z x)).trans
  apply Int.ModEq.trans V
  rw [show 1+3=3+1 by decide,pow_succ,mul_assoc]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] using E

theorem enter (G:Scene z g A B C) (P:Value z g A α₀)
    (X:x<3^3) (C₀:g x=C) (R:(q:F)≠0)
    (E:A-C=(q:F)*(i-(x:F))):∃h:F,Fits z x q α₀ i h:=by
  obtain ⟨h,H⟩:=liftSlot R (clause G P X C₀ E)
  refine ⟨h,?_⟩
  rw [Fits,place_add,show i.val+3*(h.val:ℤ)-x=i.val-(x:ℤ)+3^1*h.val by ring]
  exact H

end Torus.Pencil.Arbor.Depth.BranchRay.Prism
