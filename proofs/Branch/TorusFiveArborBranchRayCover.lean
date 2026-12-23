import TorusFiveArborCanopyBound
import TorusFiveArborBranchRayStitch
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

def Star (m:ℕ) (f:ℕ→F) (A:F) : Prop :=
  ∃l:F,∀i:F,l≠i→Links m f A i l ∨ Links m f A l i

def Cover (k:ℕ) (A:F):ℕ→(ℕ→F)→Prop
  | 0,f=>3^k≤groupSize 3 (k+1) f A ∧ groupSize 3 (k+1) f A≤2*3^k
  | t+1,f=>(∀i:F,Cover k A t (f ∘ put i)) ∧
    3^(k+t+1)<groupSize 3 (k+t+2) f A ∧ (0<t→Star (k+t) f A)

theorem Cover.down (G:Cover k A (t+1) f) (i:F):Cover k A t (f ∘ put i):=
  G.1 i

theorem Cover.lower (G:Cover k A t f):
    3^(k+t)≤groupSize 3 (k+t+1) f A:=by
  cases t with
  | zero=>exact G.1
  | succ t=>exact G.2.1.le

theorem Cover.upper (G:Cover k A t f):
    groupSize 3 (k+t+1) f A≤2*3^(k+t):=by
  induction t generalizing f with
  | zero=>exact G.2
  | succ t ih=>
    rw [←add_assoc k t 1,sizes]
    have K:=sum_le_sum (s:=univ)
      (f:=fun i:F=>groupSize 3 (k+t+1) (f ∘ put i) A)
      (g:=fun _:F=>2*3^(k+t)) (fun i _=>ih (G.down i))
    rw [sum_const,card_univ,ZMod.card,smul_eq_mul] at K
    rw [pow_succ' 3 (k+t)]
    omega

theorem Cover.find (G:Cover k A t f):
    ∃x<3^(k+t+1),f x=A:=by
  have E:0<groupSize 3 (k+t+1) f A:=lt_of_lt_of_le (Nat.pow_pos (by decide)) G.lower
  obtain ⟨x,X⟩:=card_pos.mp E
  obtain ⟨X,V⟩:=mem_filter.mp X
  exact ⟨x,mem_range.mp X,V⟩

theorem Cover.other (G:Cover k A t f):
    ∃x<3^(k+t+1),f x≠A:=by
  have E:0<away 3 (k+t+1) f A:=by
    have H:=away_sum 3 (k+t+1) f A
    rw [pow_succ' 3 (k+t)] at H
    have :=Nat.pow_pos (by decide:0<3) (n:=k+t)
    have :=G.upper
    omega
  obtain ⟨x,X⟩:=card_pos.mp E
  obtain ⟨X,V⟩:=mem_filter.mp X
  exact ⟨x,mem_range.mp X,V⟩

theorem Cover.complement (G:Cover k A t f) (V:Binary (k+t+1) f A B)
    (N:A≠B):3^(k+t)≤groupSize 3 (k+t+1) f B:=by
  have K:=V.total N
  rw [pow_succ' 3 (k+t)] at K
  have :=G.upper
  omega
end Torus.Pencil.Arbor.Depth.BranchRay
