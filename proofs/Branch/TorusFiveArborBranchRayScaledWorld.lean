import TorusFiveArborReserveMajor
import TorusFiveArborBranchRayMixed
namespace Torus.Pencil.Arbor.Depth.BranchRay.Scaled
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

def Split (k:ℕ) (A:F) : ℕ→(ℕ→F)→Prop
  | 0,f=>groupSize 3 (k+1) f A=3^k ∨ groupSize 3 (k+1) f A=2*3^k
  | t+1,f=>∀i:F,Split k A t (f ∘ put i)

theorem Split.down (M:Split k A (t+1) f) (i:F):Split k A t (f ∘ put i):=M i

theorem Split.flip (M:Split k A t f) (V:Binary (k+t+1) f A B) (N:A≠B):
    Split k B t f:=by
  induction t generalizing f with
  | zero=>
    have H:=V.total N
    rw [add_zero,pow_succ'] at H
    rw [Split] at M ⊢
    omega
  | succ t ih=>exact fun i=>ih (M.down i) (V.down i)

theorem Split.count (M:Split k A t f):
    3^(k+t)≤groupSize 3 (k+t+1) f A ∧ groupSize 3 (k+t+1) f A≤2*3^(k+t):=by
  induction t generalizing f with
  | zero=>rw [Split] at M; rw [add_zero]; omega
  | succ t ih=>
    have :=ih (M.down 0)
    have :=ih (M.down 1)
    have :=ih (M.down 2)
    rw [←add_assoc k t 1,sizes,sum3,pow_succ' 3 (k+t)]
    omega

theorem Split.find (M:Split k A t f):∃x<3^(k+t+1),f x=A:=by
  have E:0<groupSize 3 (k+t+1) f A:=lt_of_lt_of_le (Nat.pow_pos (by decide)) M.count.1
  obtain ⟨x,X⟩:=card_pos.mp E
  obtain ⟨X,V⟩:=mem_filter.mp X
  exact ⟨x,mem_range.mp X,V⟩

theorem Split.rise (M:Split k A (t+1) f)
    (Q:3^(k+t)<groupSize 3 (k+t+1) (f ∘ put i) A):3^(k+t+1)<groupSize 3 (k+t+2) f A:=by
  rw [row_sum (i:=i) _ f A (by decide:(0:F)≠1),pow_succ' 3 (k+t)]
  have :=(M.down (i+1)).count.1
  have :=(M.down (i-1)).count.1
  omega

structure World (k t n D:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A B:F):Prop where
  good:Feasible 3 (k+t+1) n z
  tint:Tint 3 (k+t+1) t z f
  binary:Binary (k+t+1) f A B
  ne:A≠B
  split:Split k A t f
  shelter:3^(k+t)<groupSize 3 (k+t+1) f A→Shelter (k+t) t D z f A

theorem world (H:Feasible 3 (k+t+1) n z) (T:Tint 3 (k+t+1) t z f)
    (V:Binary (k+t+1) f A B) (N:A≠B) (M:Split k A t f):World k t n (t+1) z f A B:=
  ⟨H,T,V,N,M,fun _=>Shelter.root _ _ _ _ _⟩

theorem World.swap (G:World k t n (t+1) z f A B):World k t n (t+1) z f B A:=
  world G.good G.tint G.binary.swap G.ne.symm (G.split.flip G.binary G.ne)
end Torus.Pencil.Arbor.Depth.BranchRay.Scaled
