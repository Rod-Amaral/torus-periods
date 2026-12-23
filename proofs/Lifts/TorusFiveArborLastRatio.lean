import TorusFiveArborLastCover
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

theorem held_ratio (H:Feasible p (m+1) (m+1+(c+t)+1) z) (L:S⊆range (p^(m+1)))
    (G:Rows p m S) (K:Together p t z S) (I:i≤c) (r:ZMod p):
    (p+(m+1)*(p-1))*(held p m t c i z S r).card≤
    p^i*(c-i+2)*(p*p^(m+1)):=by
  let T:=held p m t c i z S r
  by_cases Z:T.Nonempty
  · have V:T⊆S:=filter_subset _ _
    have E (u) (U:u∈T):=(mem_filter.mp U).2
    obtain ⟨x,X⟩:=Z
    have A:Avoid (m+1) (i+t) z r T:=avoid H (V.trans L) (G.sub V)
      ((E _ X).1.imp_right (fun P=>by omega)) (fun v U=>(E _ U).2)
    rw [show c+t=i+t+(c-i) by omega] at H
    apply (A.spread H (Nat.succ_pos _) (V.trans L) (K.sub V) le_rfl).trans
    rw [mul_assoc (p^i),mul_left_comm (c-i+2) p]
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    unfold Tall.budget
    have B:=Nat.mul_le_mul_left (c-i) (Nat.sub_le (p^(m+1)) (p^(m+1-1)))
    nlinarith
  change _*T.card≤_
  simp [not_nonempty_iff_eq_empty.mp Z]

def total (p c:ℕ):ℕ:=∑i∈range (c+1),p^i*(c-i+2)

theorem pressure (H:Feasible p (m+1) (m+1+(c+t)+1) z) (L:S⊆range (p^(m+1)))
    (G:Rows p m S) (K:Together p t z S) (A:∀x∈S,DeepPair p m t z x):
    (p+(m+1)*(p-1))*S.card≤total p c * (p*(p*p^(m+1))):=by
  apply (Nat.mul_le_mul_left _ (cover A c)).trans
  rw [mul_sum,total,sum_mul]
  apply sum_le_sum
  intro i I
  rw [mul_sum]
  apply (sum_le_sum (s:=univ) (fun r _=>held_ratio H L G K (Nat.le_of_lt_succ (mem_range.mp I)) r)).trans
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul]
  exact le_of_eq (by ring)

end Last

end Torus.Chain.Canopy
