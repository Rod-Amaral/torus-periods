import TorusFiveArborBranchRayBranch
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
variable {u₁ u₂ : ℕ}

theorem choices9 (g:F→ℕ) (Q:14≤g 0+g 1+g 2) (M:∀i:F,g i≤6):
    (∃i:F,5≤g i) ∧ (∃j k:F,k≠j ∧ 4≤g j ∧ 4≤g k) ∧
      ((∃j k:F,k≠j ∧ 5≤g j ∧ 5≤g k) ∨ ∃i:F,6≤g i):=by
  constructor
  · by_contra! L
    have :=L 0
    have :=L 1
    have :=L 2
    omega
  constructor
  · by_contra! L
    have :=L 0 1 (by decide)
    have :=L 0 2 (by decide)
    have :=L 1 2 (by decide)
    have :=M 0
    have :=M 1
    have :=M 2
    omega
  by_contra! L
  have :=L.1 0 1 (by decide)
  have :=L.1 0 2 (by decide)
  have :=L.1 1 2 (by decide)
  have :=L.2 0
  have :=L.2 1
  have :=L.2 2
  omega

theorem Grid.complete_star (G:Grid 3 n z f A B)
    (Q:∀l:F,14≤groupSize 3 3 (f ∘ put l) A) (l i:F):
    Links 2 f A i l ∨ Links 2 f A l i:=by
  have E (o:F):=choices9 (weight 2 f A o) (by
    have :=Q o
    rw [sizes,sum3] at this
    exact this) (fun e=>((G.mixed.down o).down e).count.2)
  rcases (E l).2.2 with ⟨o,e,N,U,V⟩|⟨h,H⟩
  · obtain ⟨h,H⟩:=(E i).1
    left
    exact ⟨h,o,e,N,by omega,by omega,by omega,by norm_num;omega,by norm_num;omega⟩
  obtain ⟨o,e,N,U,V⟩:=(E i).2.1
  right
  exact ⟨h,o,e,N,by omega,by omega,by omega,by norm_num;omega,by norm_num;omega⟩

theorem Grid.all_share (G:Grid 5 14 z f A B) (K:Ceiling f A q)
    (Q:14≤q) (E:3*q≤weight 4 f A i l):
    PartialPrefix 3 4 6 (localz z i l) (localf f i l) A:=by
  have H:=G.cell i l
  have M:3^3<weight 4 f A i l:=by norm_num;omega
  have W:=(H.shelter M).rich (by decide)
  have J (e:F):14≤groupSize 3 3 (localf f i l ∘ put e) A:=Q.trans_eq (K.equal E e).symm
  obtain ⟨y,Y,C⟩:=(H.mixed.down 0).find
  exact stitch W H.good.lip H.tint (fun h=>G.branch_share K Q (K.equal E h))
    (fun h _=>H.complete_star J 0 h) Y C (by decide)
end Torus.Pencil.Arbor.Depth.BranchRay
