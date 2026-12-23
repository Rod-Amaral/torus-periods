import TorusFiveArborBranchRayGrid
namespace Torus.Pencil.Arbor.Depth.BranchRay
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

theorem Grid.down (G:Grid (m+2) (n+1) z f A B) (i:F):
    Grid (m+1) n (child z i) (f ∘ put i) A B:=by
  refine ⟨G.good.restrict i,G.tint.down G.good.lip i,G.binary.down i,G.ne,G.mixed.down i,?_⟩
  intro Q
  have P:=G.shelter (G.mixed.rise Q)
  have W:=G.mixed.flip G.binary G.ne
  constructor
  · exact P.shield.down G.good G.tint (Visible.of_common G.ne (fun l _=>(W.down l).find))
  · obtain ⟨y,Y,C⟩:=(W.down (i+1)).find
    exact P.openAt.step G.good G.tint ⟨i+1,by simp,y,Y,fun E=>G.ne (E.symm.trans C)⟩
  intro _
  apply (P.rich (by omega)).down G.good G.tint G.ne Q
  exact fun l _ j=>((W.down l).down j).count.1

theorem Grid.nine (G:Grid 1 n z f A B) (Q:4≤groupSize 3 2 f A):
    Gain 2 6 z f A:=by
  have C:Cover 0 A 1 f:=by
    exact ⟨fun i=>G.mixed.down i,Q,fun L=>(Nat.lt_irrefl 0 L).elim⟩
  exact C.gain (G.shelter Q) G.good G.tint G.binary G.ne (by decide)

theorem Grid.nine_price (G:Grid 1 n z f A B) (Q:5≤groupSize 3 2 f A):
    ∃x<3^2,f x=A ∧ groupSize 3 2 f A+1≤Duet.late 2 1 6 z x:=by
  obtain ⟨x,X,C,K⟩:=Canopy.pressure G.good.lip (G.nine (by omega)) (by omega) 1
  refine ⟨x,X,C,le_trans ?_ K⟩
  have H:=G.mixed.count.2
  norm_num at H
  rcases (show groupSize 3 2 f A=5 ∨ groupSize 3 2 f A=6 by omega) with E|E <;> rw [E] <;> decide

def Margin (m R:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F) : Prop :=
  ∀d:ℕ,m<d→d<6→∀r:F,r≠0→∀x<3^(m+1),f x=A→load (m+1) d r z x<R

theorem Margin.down (M:Margin (m+1) R z f A)
    (G:Grid (m+1) n z f A B)
    (L:R≤3*q) (Q:∀l:F,groupSize 3 (m+1) (f ∘ put l) A<3*q) (i:F):
    Margin m q (child z i) (f ∘ put i) A:=by
  intro d K W r P x X C
  by_cases E:d=m+1
  · subst d
    have H:=Duet.reset (i:=i) (q:=3*q-1) G.binary G.ne G.good G.tint (fun l _=>by
      have :=Q l;omega)
    have :=H.bound x X C r P
    have :=Q i
    omega
  have Y:=M _ (by omega) W r P _ (put_lt i X) C
  rw [load_step G.good.lip] at Y
  omega
end Torus.Pencil.Arbor.Depth.BranchRay
