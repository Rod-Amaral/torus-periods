import TorusFiveArborHalvesHeight
namespace Torus.Pencil.Arbor.Depth.Halves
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

theorem parity_pairs (q u:ℕ) (U:u<2):
    ((range (2*q)).filter (fun x=>x%2=u)).card=q:=by
  induction q with
  | zero=>simp
  | succ q ih=>
    rw [card_filter] at ih ⊢
    rw [show 2*(q+1)=2*q+1+1 by omega,sum_range_succ,sum_range_succ,ih]
    by_cases V:u=0
    · simp [V]
    have W:u=1:=by omega
    simp [W]

theorem parity_count (V:∀x<3^m,f x=A ↔ x%2=u) (U:u<2):
    Heavy 0 m f A ∨ Light 0 m f A:=by
  obtain ⟨q,Q⟩:=show Odd (3^m:ℕ) from (by decide:Odd (3:ℕ)).pow
  have E:groupSize 3 m f A=((range (3^m)).filter fun x=>x%2=u).card:=by
    unfold groupSize
    congr 1
    apply filter_congr
    exact fun _ X=>V _ (mem_range.mp X)
  have H:=parity_pairs q u U
  rw [card_filter] at H
  rw [Q,card_filter,sum_range_succ,H] at E
  unfold Heavy Light
  rw [zero_add,E,Q,pow_zero]
  split <;> omega

theorem parity_balanced (V:∀x<3^m,f x=A ↔ x%2=u) (U:u<2):Balanced 0 A m f:=by
  induction m generalizing u f with
  | zero=>exact .leaf (parity_count V U)
  | succ m ih=>
    refine .more (parity_count V U) ?_
    intro i
    apply ih (u:=(u+i.val)%2) _ (by omega)
    intro x X
    rw [Function.comp_apply,V _ (put_lt i X),put]
    omega
end Torus.Pencil.Arbor.Depth.Halves
