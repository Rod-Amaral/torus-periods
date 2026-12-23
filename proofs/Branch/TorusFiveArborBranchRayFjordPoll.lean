import TorusFiveArborBranchRayFjordJoin
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fjord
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

theorem tight (G:Atlas z f A B C):Tight 2 f:=by
  intro i l X
  have E:=sum3labels (localf f i l) 3 G.ne G.left G.right
  have :=G.lower i l;have :=G.swap.lower i l
  have :=thirteen G i l;have :=thirteen G.swap i l
  change groupSize 3 3 (localf f i l) X≤13
  norm_num only [Nat.reducePow] at E
  rcases (show ∀A B C D:F,A≠B→A≠C→B≠C→D=A ∨ D=B ∨ D=C by decide)
    A B C X G.ne G.left G.right with rfl|rfl|rfl <;>omega

theorem base (P:Tight 0 f) (V:Fern.Rows 1 z f L) (H:Beam 3 2 z) (T:Tint 3 3 2 z f)
    (O:A≠B) (Y:A≠C) (Z:B≠C) (D:(merge L).win C=0) (X:5≤(merge L).win A):
    (Same A B 1 f ∨ Special f A B) ∧ 12≤groupSize 3 3 f A ∧ 12≤groupSize 3 3 f B:=by
  have Q (i:F):Thicket.Local ((L i).win A) (matrix f 2 i A) (matrix f 2 i B) (matrix f 2 i C):=
    local9 (V i) O Y Z (absent_row D i)
  have J (i l h:F) (I:i≠l) (K:i≠h) (N:l≠h) (M:0<matrix f 2 h C):
      (L i).win A=(L l).win A:=by
    apply (Firth.limits V H T).rules.equal I K N O Y Z D
    rw [matrix,(V h).model.count,absent_row D] at M;omega
  have S:=P A
  have U:=P B
  rw [matrix_sum f 2,sumcol] at S U ⊢
  simp only [merge,BranchRay.sum3] at X
  have E:=Thicket.ratio (Q 0) (Q 1) (Q 2) X S U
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

theorem share (P:Tight (m+1) f) (V:Fern.Rows (m+2) z f L)
    (H:Beam (m+4) (m+3) z) (T:Tint 3 (m+4) (m+3) z f)
    (G:Quorum.Model (m+3) f D₀)
    (O:A≠B) (Y:A≠C) (Z:B≠C) (X:D₀.win C=0) (W:3^(m+3)<2*D₀.win A)
    (i:F):(L i).win C=0 ∧ 3^(m+2)<2*(L i).win A:=by
  have K:=Firth.limits V H T
  have R₀ (A:F):D₀.win A=∑i:F,(L i).win A:=
    win_unique G (Quorum.Model.join (fun i=>(V i).model) K.rules) A
  rw [R₀] at X W
  have D (i:F):(L i).win C=0:=absent_row (L:=L) X i
  have R (i l:F):(L i).win A=(L l).win A:=by
    by_cases I:i=l
    · rw [I]
    obtain ⟨h,J,E⟩:=Torus.Pencil.Trio.other I
    apply K.rules.equal I E.symm J.symm O Y Z X
    have N:=(P.down h).live C
    rw [(V h).model.count,D] at N;omega
  rw [sum3,R 0 i,R 1 i,R 2 i,pow_succ'] at W
  exact ⟨D i,by omega⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Fjord
