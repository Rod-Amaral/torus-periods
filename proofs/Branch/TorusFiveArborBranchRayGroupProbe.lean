import TorusFiveArborBranchRayGroupLarge
namespace Torus.Pencil.Arbor.Depth.BranchRay.Groups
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

theorem Band.best (G:Band 1 6 z f A B)
    (Q:14≤groupSize 3 3 f A) (M:∀R:ℕ,groupSize 3 3 f A<3*R→Margin 2 R z f A):
    ∃e:F,5≤groupSize 3 2 (f ∘ put e) A ∧
      (16≤groupSize 3 3 f A→6≤groupSize 3 2 (f ∘ put e) A) ∧
      PartialPrefix 3 3 6 z f A ∧
      ∃x<3^2,f (put e x)=A ∧ groupSize 3 2 (f ∘ put e) A+1≤Duet.late 2 1 6 (child z e) x:=by
  obtain ⟨e,_,W⟩:=exists_max_image (univ:Finset (ZMod 3))
    (fun h=>groupSize 3 2 (f ∘ put h) A) univ_nonempty
  have E (l:F):groupSize 3 2 (f ∘ put l) A≤groupSize 3 2 (f ∘ put e) A:=W _ (mem_univ l)
  have V (l:F):groupSize 3 3 f A≤groupSize 3 2 (f ∘ put l) A+
      2*groupSize 3 2 (f ∘ put e) A:=by
    rw [row_sum (i:=l) 2 f A (by decide:(0:F)≠1)]
    have :=E (l+1)
    have :=E (l-1)
    omega
  have U:=V e
  have J (l:F) (P:groupSize 3 2 (f ∘ put l) A=groupSize 3 2 (f ∘ put e) A):=
    (G.down l).toNode.nine (by omega) (G.down l).upper (by
      intro L
      exact G.toNode.tight (M 6 (by omega)) le_rfl (fun h=>by have :=E h;norm_num;omega) l)
  refine ⟨e,by omega,by omega,?_,(J e rfl).2⟩
  by_cases L:groupSize 3 3 f A<3*groupSize 3 2 (f ∘ put e) A
  · exact (M _ L).dominate G.good.lip G.tint (by decide) (J e rfl).1 le_rfl (by omega)
  apply G.toNode.merge (by decide)
  · intro l;have :=V l;norm_num;omega
  intro l
  exact (J l (by have :=V l;have :=E l;omega)).1

theorem Band.peak27 (G:Band 4 6 z f A B) (K:Ceiling f A q)
    (Q:14≤q) (E:count27 f A i l h=q):
    PartialPrefix 3 3 6 (child (localz z i l) h) (localf f i l ∘ put h) A ∧
      ∃x<3^3,(localf f i l ∘ put h) x=A ∧
      q+13≤Duet.late 3 1 6 (child (localz z i l) h) x ∧
      (16≤q→q+15≤Duet.late 3 1 6 (child (localz z i l) h) x):=by
  have H:=(G.cell i l).down h
  unfold count27 at E
  obtain ⟨e,I,J,P,x,X,C,D₁⟩:=H.best (Q.trans_eq E.symm)
    (fun R L=>G.branch_margin K (E.symm.trans_lt L) i l h)
  have D₂:=late_charge H.good.lip P (i:=e) X C 1
  refine ⟨P,put e x,put_lt _ X,C,?_⟩
  norm_num at D₂
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Groups
