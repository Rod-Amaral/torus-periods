import TorusFiveArborBranchRayThicketSpecial
namespace Torus.Pencil.Arbor.Depth.BranchRay.Thicket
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


def Tight : ℕ→(ℕ→F)→Prop
  | 0,f=>∀A:F,groupSize 3 3 f A≤13
  | m+1,f=>∀i:F,Tight m (f ∘ put i)

theorem Tight.down (P:Tight (m+1) f) (i:F):Tight m (f ∘ put i):=P i

theorem Tight.bound (P:Tight m f) (A:F):groupSize 3 (m+3) f A≤13*3^m:=by
  induction m generalizing f with
  | zero=>exact P A
  | succ m ih=>
    rw [matrix_sum f (m+3),sumcol,pow_succ']
    have :=ih (P.down 0)
    have :=ih (P.down 1)
    have :=ih (P.down 2)
    unfold matrix
    omega

theorem Tight.live (P:Tight m f) (A:F):0<groupSize 3 (m+3) f A:=by
  have E:=Peak.three_labels f (m+3) A one_ne_zero
  have :=P.bound (A+1)
  have :=P.bound (A-1)
  rw [pow_add] at E
  have :=(show 0<3^m by positivity)
  norm_num only [Nat.reducePow] at E
  omega

theorem Tight.base (P:Tight 0 f) (V:Rows 1 z f L) (H:Feasible 3 3 n z) (T:Tint 3 3 2 z f)
    (O:A≠B) (Y:A≠C) (Z:B≠C) (D:(merge L).win C=0) (X:5≤(merge L).win A):
    (Same A B 1 f ∨ Special f A B) ∧ 12≤groupSize 3 3 f A ∧ 12≤groupSize 3 3 f B:=by
  have Q (i:F):Local ((L i).win A) (matrix f 2 i A) (matrix f 2 i B) (matrix f 2 i C):=
    local9 (V i) O Y Z (absent_row D i)
  have J (i l h:F) (I:i≠l) (K:i≠h) (N:l≠h) (M:0<matrix f 2 h C):
      (L i).win A=(L l).win A:=by
    apply (V.limits H T).rules.equal I K N O Y Z D
    rw [matrix,(V h).model.count,absent_row D] at M;omega
  have S:=P A
  have U:=P B
  rw [matrix_sum f 2,sumcol] at S U ⊢
  simp only [merge,BranchRay.sum3] at X
  have E:=ratio (Q 0) (Q 1) (Q 2) X S U
    (J 1 2 0 (by decide) (by decide) (by decide))
    (J 0 2 1 (by decide) (by decide) (by decide))
    (J 0 1 2 (by decide) (by decide) (by decide))
  rw [matrix_sum f 2,sumcol]
  refine ⟨?_,E.2.1,E.2.2.1.ge⟩
  rcases E.2.2.2 with F₁|F₁
  · left
    intro i
    have M:4≤matrix f 2 i A ∧ 4≤matrix f 2 i B ∧ (L i).win A=2:=by
      rcases Torus.Pencil.Trio.cases3 i with rfl|rfl|rfl <;>omega
    exact ⟨M.1,M.2.1,_,by norm_num;omega,(V i).model.win A⟩
  right
  refine ⟨?_,?_,?_⟩
  · intro i
    rcases Torus.Pencil.Trio.cases3 i with rfl|rfl|rfl <;>omega
  · intro i
    rcases Torus.Pencil.Trio.cases3 i with rfl|rfl|rfl <;>omega
  rcases F₁.2.2.2.2.2.2 with E₁|E₁|E₁
  · exact ⟨0,E₁⟩
  · exact ⟨1,E₁⟩
  exact ⟨2,E₁⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Thicket
