import TorusFiveArborCanopyBound
namespace Torus.Pencil.Arbor.Depth.Canopy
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
open Torus.PrimeBudget

def Blocks (k:ℕ) (A:F) : ℕ→(ℕ→F)→Prop
  | 0,f=>groupSize 3 k f A=0 ∨ groupSize 3 k f A=3^k
  | t+1,f=>∀i:F,Blocks k A t (f ∘ put i)

theorem blocks (L:Lip 3 z) (T:Tint 3 (k+t+1) t z f) (A:F):
    Blocks k A (t+1) f:=by
  induction t generalizing z f with
  | zero=>
    intro i
    by_cases V:0<groupSize 3 k (f ∘ put i) A
    · obtain ⟨x,X⟩:=card_pos.mp V
      obtain ⟨X,C⟩:=mem_filter.mp X
      exact Or.inr (Sector.solid T L (mem_range.mp X) C)
    exact Or.inl (by omega)
  | succ t ih=>exact fun i=>ih (L.sub i) (T.down L i)

theorem Blocks.multiple (E:Blocks k A t f):
    3^k∣groupSize 3 (k+t) f A:=by
  induction t generalizing f with
  | zero=>
    change 3^k∣groupSize 3 k f A
    rcases E with H|H
    · rw [H];exact dvd_zero _
    rw [H]
  | succ t ih=>
    rw [←add_assoc k t 1,sizes]
    exact Finset.dvd_sum (fun i _=>ih (E i))

theorem all_cost (k:ℕ):
    3*Torus.PrimeBudget.cost 3 k (3^k-1)=2*k*3^k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    have H:=Nat.pow_pos (by decide:0<3) (n:=k)
    rw [Torus.PrimeBudget.cost,pow_succ' 3 k,show (3*3^k-1)/3=3^k-1 by omega,
      show 2*(k+1)=2*k+2 by omega,add_mul,mul_left_comm (2*k) 3,←ih]
    omega
end Torus.Pencil.Arbor.Depth.Canopy
