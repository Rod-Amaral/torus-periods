import TorusFiveArborBranchRayScaledFrozen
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

structure Node (m:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A B:F):Prop where
  good:Feasible 3 (m+1) (m+1+8) z
  tint:Tint 3 (m+1) m z f
  binary:Binary (m+1) f A B
  ne:A≠B
  margin:Margin m (3^m) z f A
  shield:Sector.Shield 3 (m+1) m 6 z f A

theorem node (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B):Node 5 z f A B:=
  ⟨H,T,V,N,by intro d J W;omega,(Shelter.root 5 5 z f A).shield⟩

theorem Node.swap (G:Node 5 z f A B):Node 5 z f B A:=
  node G.good G.tint G.binary.swap G.ne.symm

theorem Node.tight (G:Node (m+1) z f A B) (M:Margin (m+1) R z f A)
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

theorem Node.down (G:Node (m+1) z f A B)
    (Q:∀l:F,groupSize 3 (m+1) (f ∘ put l) A<3^(m+1)) (i:F):
    Node m (child z i) (f ∘ put i) A B:=by
  refine ⟨G.good.restrict i,G.tint.down G.good.lip i,G.binary.down i,G.ne,?_,?_⟩
  · exact G.tight G.margin (by rw [pow_succ']) (by rw [←pow_succ'];exact Q) i
  apply G.shield.down G.good G.tint
  apply Visible.of_common G.ne
  intro l _
  have P:0<groupSize 3 (m+1) (f ∘ put l) B:=by
    have :=(G.binary.down l).total G.ne
    have :=Q l
    omega
  obtain ⟨y,Y⟩:=card_pos.mp P
  obtain ⟨Y,C⟩:=mem_filter.mp Y
  exact ⟨y,mem_range.mp Y,C⟩

theorem Node.merge (G:Node (m+1) z f A B) (J:m+1<6)
    (Q:∀l:F,3^(m+1)<2*groupSize 3 (m+1) (f ∘ put l) A)
    (P:∀l:F,PartialPrefix 3 (m+1) 6 (child z l) (f ∘ put l) A):
    PartialPrefix 3 (m+2) 6 z f A:=
  Sector.assemble G.shield G.good.lip G.tint (fun l _ _ _=>Q l) P J
end Torus.Pencil.Arbor.Depth.BranchRay.Groups
