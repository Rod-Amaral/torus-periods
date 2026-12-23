import TorusFiveArborBranchRayIsland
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

def Mixed (A:F) : ℕ→(ℕ→F)→Prop
  | 0,f=>1≤groupSize 3 1 f A ∧ groupSize 3 1 f A≤2
  | m+1,f=>∀i:F,Mixed A m (f ∘ put i)

theorem Mixed.down (M:Mixed A (m+1) f) (i:F):Mixed A m (f ∘ put i):=M i

theorem Mixed.flip (M:Mixed A m f) (V:Binary (m+1) f A B) (N:A≠B):Mixed B m f:=by
  induction m generalizing f with
  | zero=>
    have H:=V.total N
    norm_num at H
    exact ⟨by have :=M.2;omega,by have :=M.1;omega⟩
  | succ m ih=>exact fun i=>ih (M.down i) (V.down i)

theorem Mixed.count (M:Mixed A m f):
    3^m≤groupSize 3 (m+1) f A ∧ groupSize 3 (m+1) f A≤2*3^m:=by
  induction m generalizing f with
  | zero=>exact M
  | succ m ih=>
    have :=ih (M.down 0)
    have :=ih (M.down 1)
    have :=ih (M.down 2)
    rw [sizes,sum3,pow_succ' 3 m]
    omega

theorem Mixed.find (M:Mixed A m f):∃x<3^(m+1),f x=A:=by
  have E:0<groupSize 3 (m+1) f A:=lt_of_lt_of_le (Nat.pow_pos (by decide)) M.count.1
  obtain ⟨x,X⟩:=card_pos.mp E
  obtain ⟨X,V⟩:=mem_filter.mp X
  exact ⟨x,mem_range.mp X,V⟩

theorem Mixed.rise (M:Mixed A (m+1) f)
    (Q:3^m<groupSize 3 (m+1) (f ∘ put i) A):3^(m+1)<groupSize 3 (m+2) f A:=by
  rw [row_sum (i:=i) _ f A (by decide:(0:F)≠1),pow_succ' 3 m]
  have :=(M.down (i+1)).count.1
  have :=(M.down (i-1)).count.1
  omega

theorem Mixed.spread (M:Mixed A 5 f):Spread f A:=by
  intro i l
  exact ((M.down i).down l).count

structure Grid (m n:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A B:F):Prop where
  good:Feasible 3 (m+1) n z
  tint:Tint 3 (m+1) m z f
  binary:Binary (m+1) f A B
  ne:A≠B
  mixed:Mixed A m f
  shelter:3^m<groupSize 3 (m+1) f A→Shelter m m 6 z f A

theorem grid (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 6 f A B) (N:A≠B) (M:Mixed A 5 f):Grid 5 14 z f A B:=
  ⟨H,T,V,N,M,fun _=>Shelter.root _ _ _ _ _⟩

theorem Grid.swap (G:Grid 5 14 z f A B):Grid 5 14 z f B A:=
  grid G.good G.tint G.binary.swap G.ne.symm (G.mixed.flip G.binary G.ne)
end Torus.Pencil.Arbor.Depth.BranchRay
