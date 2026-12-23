import TorusFiveArborBranchRayHavenScale
namespace Torus.Pencil.Arbor.Depth.BranchRay.Haven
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
open Torus.Pencil.Arbor.Depth.BranchRay.Harbor

theorem repeat_rows (H:Feasible 3 3 (n+2) z) (T:Tint 3 3 (d+2) z f)
    (Q:FlatView 3 3 (d+2) q 2 z) (R:(q:F)≠0)
    (S:∀i:F,∃v:ℕ,(v:F)≠0 ∧ FlatView 3 2 (d+1) v 2 (child z i)):
    ∃A B:F,(∀i u:F,matrix f 2 i u=3*Pure.count A B u) ∧
      ∀i j u:F,matrix (f ∘ put i) 1 j u=Pure.count A B u:=by
  have E (i:F):∃a b:F,∀j u:F,matrix (f ∘ put i) 1 j u=Pure.count a b u:=by
    obtain ⟨v,V,L⟩:=S i
    exact nine (H.restrict i) (T.down H.lip i) L V
  choose a b W using E
  have C (i u:F):matrix f 2 i u=3*Pure.count (a i) (b i) u:=by
    change groupSize 3 2 (f ∘ put i) u=_
    rw [matrix_sum,sumcol,W,W,W]
    omega
  obtain ⟨A,B,U⟩:=align H T Q R (fun j=>⟨a j,b j,C j⟩)
  refine ⟨A,B,U,fun i j u=>?_⟩
  have L:=U i u
  rw [C] at L
  rw [W]
  norm_num only [pow_one] at L
  omega

theorem screen (H:Lip 3 z) (Q:FlatView 3 (m+2) d q 2 z)
    (P:PartialPrefix 3 (m+1) d (child z i) f A):
    Screened m d (child z i) f A (q:F):=by
  intro U L V
  by_cases W:U.Nonempty
  · obtain ⟨u,F₀⟩:=W
    have X:=(L _ F₀).1
    rw [←card_image_of_injective U (put_injective i)]
    apply Q _ (put_lt i X)
    · intro w W₁
      obtain ⟨y,Y,rfl⟩:=mem_image.mp W₁
      exact mem_range.mpr (put_lt i (L y Y).1)
    intro w W₁
    obtain ⟨v,Y,rfl⟩:=mem_image.mp W₁
    have D:matchAt 3 d 0 (q:F) ((v:ℤ)-u) (child z i v-child z i u):=by
      apply tint_match (d:=d) (j:=0)
        (by rw [zero_add];exact P _ X (L u F₀).2 _ (L v Y).1 (L v Y).2) (by rw [pow_zero,one_mul])
      simpa using V _ F₀ _ Y
    obtain ⟨A₁,B₁⟩:=Sector.transfer H i ⟨by simp,D⟩
    apply change_slope (j:=1) (s:=1) A₁ B₁
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    rw [Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [not_nonempty_iff_eq_empty.mp W,card_empty]
  exact Nat.zero_le _
end Torus.Pencil.Arbor.Depth.BranchRay.Haven
