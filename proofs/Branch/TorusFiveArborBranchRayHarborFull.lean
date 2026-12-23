import TorusFiveArborBranchRayHarborLit
namespace Torus.Pencil.Arbor.Depth.BranchRay.Harbor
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

theorem Panel.cover (P:Panel z f A B C) (Y:9<matrix f 4 i B):
    Reciprocal.emptyClasses 4 2 i f B=∅:=by
  apply eq_empty_iff_forall_notMem.mpr
  intro w W
  obtain ⟨U,N⟩:=mem_filter.mp W
  obtain ⟨l,u,u₁,rfl⟩:=breakdown (mem_range.mp U)
  obtain ⟨h,v,v₁,rfl⟩:=breakdown u₁
  have K:=Forest.uniform6 (P.stage i) (P.mixed Y) (P.peak Y l) h
  have L:0<matrix ((f ∘ put i) ∘ put l) 2 h B:=by
    by_contra! R
    have :=Ferry.total ((f ∘ put i) ∘ put l) 2 h P.ab P.ac P.bc
    have D:0<matrix ((f ∘ put i) ∘ put l) 2 h C:=by omega
    obtain ⟨x,X,V⟩:=Wave.present_iff.mpr D
    have E:0<matrix f 4 i C:=Wave.present_iff.mp ⟨_,put_lt l (put_lt h X),V⟩
    rw [P.binary] at E
    omega
  obtain ⟨x,X,Z⟩:=Wave.present_iff.mpr L
  apply N _ (put_lt l (put_lt h X)) _ Z
  rw [Nat.modEq_iff_dvd,Nat.cast_pow,dx,dx,←mul_assoc,←pow_two]
  exact dvd_mul_right _ _

theorem Panel.full (P:Panel z f A B C) (Y:9<matrix f 4 i B)
    (I:l≠i) (S:Solid 3 4 (f ∘ put l) A):False:=by
  let r:=(B-A)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr P.ab.symm) (sub_ne_zero.mpr I.symm)
  have K:B-A=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  have S₀:Solid 3 3 ((f ∘ put l) ∘ put 0) A:=fun _ X=>S _ (put_lt _ X)
  have H:Feasible 3 3 11 (localz z l 0):=(P.grid.good.restrict l).restrict 0
  have D:Reciprocal.Block 3 2 3 (put l ∘ put 0) z (localz z l 0):=
    ((Reciprocal.Block.same 3 3 (localz z l 0)).prepend
      (P.grid.good.restrict l).lip).prepend P.grid.good.lip
  have M (x:ℕ) (X:x<3^3):load 3 3 r (localz z l 0) x=0:=by
    have E:=Reciprocal.gaps (a:=2) (j:=2) P.grid.tint S I K P.grid.good.free R D
      (by decide) X (put_cast _ _)
    rw [P.cover Y,card_empty] at E
    exact Nat.eq_zero_of_le_zero E
  have T:=prefixSilent H (Harbor.lock P.grid P.lock S₀) R M
  have Q:Prefix 3 3 4 (localz z l 0):=
    fun x X y Y=>T.decide_more (by decide) H 0 x X y Y (by simp)
  exact Harbor.impossible P.grid Q R fun x X=>by rw [M _ X];decide

theorem Panel.nine (P:Panel z f A B C) (i:F):matrix f 4 i B≤9:=by
  by_contra! Y
  apply P.bright Y
  intro l L
  by_contra! J
  have N:=P.sum l
  exact P.full Y L.symm (Groups.enough (show 3^4≤matrix f 4 l A by omega))

theorem Panel.total (P:Panel z f A B C):groupSize 3 5 f B≤27:=by
  have :=P.nine 0
  have :=P.nine 1
  have :=P.nine 2
  rw [matrix_sum,sumcol]
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Harbor
