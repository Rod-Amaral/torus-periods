import TorusFiveArborHorizonTwin
import TorusFiveArborBarrierShut
namespace Torus.Pencil.Arbor.Depth.Horizon
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

variable {S : ZMod p → Finset (ZMod p)} {C D : ZMod p}
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan
local notation "sprig" => Torus.Chain.Canopy.Last.branch
variable {P W : Finset (ZMod p)}
open Torus.Pencil.Arbor.Depth.Tangent
open Torus.Pencil.Arbor.Depth.Cluster

open Torus.Pencil.Arbor.Depth.Narrow
variable {v₁ v₂ v₃ : ZMod p → ZMod p}
open Torus.Chain.Canopy Torus.Compression.Pivot.Majority.Rays.Fan.Tall
open Torus.Pencil.Arbor.Depth.Harbor

noncomputable section

theorem totals (m:ℕ) (z:ℕ→ℤ) (A:F):
    totalSize p m z A=∑i:F,insideSize p m z A i:=by
  unfold totalSize insideSize tags
  rw [sum_digits]
  apply sum_congr rfl
  intro i _
  rw [sum_image]
  intro x _ y _ E
  simpa only [put_div] using congrArg (fun u:ℕ=>u/p) E

theorem Majority.some_tight (G:Majority p m z A B k):
    ∃i:F,(∃x:ℕ,x∈high p m z A i k) ∧ awaySize p m z A i=k*p^(m+1):=by
  by_contra! L
  have E (i:F):p^m∣insideSize p m z A i:=by
    rw [G.exact i]
    apply dvd_add (dvd_mul_right _ _)
    by_cases V:∃x:ℕ,x∈high p m z A i k
    · obtain ⟨x,X⟩:=V
      have W:high p m z A i k=tags p m i:=by
        apply Subset.antisymm (filter_subset _ _)
        intro y Y
        by_contra Z
        exact L i ⟨x,X⟩ (G.tight_of X Y Z)
      rw [W,tags_size]
    rw [show high p m z A i k=∅ from eq_empty_iff_forall_notMem.mpr
      fun x X=>V ⟨x,X⟩,card_empty]
    exact dvd_zero _
  have K:p^m∣totalSize p m z A:=by
    rw [totals]
    exact dvd_sum (fun i _=>E i)
  obtain ⟨i,_,x,X⟩:=G.twice 0
  have J:=lt_of_le_of_ne (G.out X) (L i ⟨x,X⟩)
  have D:=row_split m z A i
  have M:p^m∣awaySize p m z A i:=(Nat.dvd_add_iff_left (E i)).mpr (by rw [D];exact K)
  obtain ⟨r,R⟩:=M
  have U:p^m*r<p^m*(k*p):=by
    rw [R,pow_succ] at J
    nlinarith only [J]
  have V:=Nat.mul_le_mul_left (p^m) (show r+1≤k*p from Nat.lt_of_mul_lt_mul_left U)
  have Y:=G.exact i
  have C:#(high p m z A i k)≤p^m:=(card_le_card (filter_subset _ _)).trans_eq (tags_size i m)
  have F₀:=congrArg (·*p^(m+1)) G.odd
  have F₁:=congrArg (p^m*·) G.odd
  rw [←pow_succ] at F₁
  have F₂:=congrArg (k*·) (pow_succ p m)
  nlinarith only [G.more,D,R,V,Y,C,F₀,F₁,F₂,Nat.pow_pos (prime p).pos (n:=m)]

end

end Torus.Pencil.Arbor.Depth.Horizon
