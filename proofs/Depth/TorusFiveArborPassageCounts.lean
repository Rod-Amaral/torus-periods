import TorusFiveArborPassageSplit
namespace Torus.Pencil.Arbor.Depth.Passage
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

open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
set_option maxHeartbeats 2100000
open Torus.Pencil.Arbor.Depth.BranchRay.Foray

theorem nonzero_small (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (R:r≠0) (U:0<rays (matrix f 5) i A r) (V:0<rays (matrix f 5) i A (-r))
    (W:0<groupSize 3 5 g B):rays (matrix f 5) i A r≤groupSize 3 5 g B:=by
  have K:=Foray.balance H T S R Q U V 0 B
  have X:0<matrix g 4 0 B:=Nat.pos_of_ne_zero (fun Z=>by rw [Z,mul_zero] at K; exact W.ne K)
  rw [←K]
  exact Foray.cell_cost H T S R U Q X


theorem triangle (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (S:Solid 3 (a+1) (f ∘ put i) A) (Q:Tint 3 (a+1) d (child z i) g)
    (R:r≠0) (U:0<rays (matrix f (a+1)) i A r) (l B:F):
    2*matrix g a l B≤groupSize 3 (a+1) g B:=by
  by_cases P:0<matrix g a l B
  · obtain ⟨x,X,C⟩:=Wave.present_iff.mpr P
    have D:=H.high_odd (by decide)
    obtain ⟨q,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have E:=Peak.limit (H.restrict i) Q (neg_ne_zero.mpr R) (i:=l) X C
    have V:=Foray.line_eq H T S R U Q l B
    have K:=full_sums g B l a
    rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl
    · rw [show -(1:F)=2 by decide] at E
      omega
    rw [show -(2:F)=1 by decide] at E
    omega
  omega

theorem single_half (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (R:r≠0) (U:0<rays (matrix f 5) i A r)
    (N:0<groupSize 3 5 g B):2*rays (matrix f 5) i A r≤3*groupSize 3 5 g B:=by
  obtain ⟨x,Y₀⟩:=card_pos.mp N
  obtain ⟨u,y,B₀,rfl⟩:=breakdown (mem_range.mp (mem_filter.mp Y₀).1)
  have P:=Foray.cell_cost H T S R U Q (l:=u) (B:=B)
    (Wave.present_iff.mp ⟨y,B₀,(mem_filter.mp Y₀).2⟩)
  have E:=triangle H T S Q R U u B
  norm_num only [Nat.reduceAdd] at P E
  omega

theorem exterior (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (O:OpenTips 4 g):
    (∃U V:F,U≠V ∧ Binary 5 g U V) ∨ 675≤groupSize 3 6 f A:=by
  obtain ⟨_,U,V,W,I,J,K,_,_,D⟩:=several H T S Q O
  by_cases N:0<groupSize 3 5 g W
  · right
    have X:=full_sums f A i 5
    have P:matrix f 5 i A=3^5:=full_size S
    rw [P] at X
    norm_num only [Nat.reduceAdd,Nat.reducePow] at X
    by_cases M₁:0<rays (matrix f 5) i A 1
    · by_cases M₂:0<rays (matrix f 5) i A 2
      · have :=nonzero_small H T S Q one_ne_zero M₁ M₂ N
        have :=nonzero_small H T S Q (by decide:(2:F)≠0) M₂ M₁ N
        omega
      have :=single_half H T S Q one_ne_zero M₁ N
      omega
    by_cases M₂:0<rays (matrix f 5) i A 2
    · have :=single_half H T S Q (by decide:(2:F)≠0) M₂ N
      omega
    omega
  left
  refine ⟨U,V,I,fun x X=>?_⟩
  rcases (show ∀a b c d:F,a≠b→a≠c→b≠c→d=a∨d=b∨d=c by decide)
    U V W (g x) I J K with E|E|E
  · exact Or.inl E
  · exact Or.inr E
  exact False.elim (N (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr X,E⟩⟩))

end Torus.Pencil.Arbor.Depth.Passage
