import TorusFiveArborJumpTrials
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

namespace Jump
open Torus.Chain.Divide Torus.RowGraph
variable {q C h D:ℕ} {I J:ZMod p} {w:ℕ→ℤ}

def Tail (p m q:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  ∀k:ℕ,p^k*many p m z k≤p^(m+1)*trials p q k

theorem at_zero (P:0<q):p^0*many p m z 0≤p^(m+1)*trials p q 0:=by
  simp [many,trials,P]

theorem leaf (P:0<q):Tail p 0 q z:=by
  rintro (_|k)
  · exact at_zero P
  simp [many,steps]

theorem Tail.moving (H:Feasible p (m+2) n z) (O:2<p) (V:¬Quiet p (m+2) z)
    (A:Active (root p z)) (F:Funds p (m+1) b q z) (P:0<q)
    (Y:∀i:ZMod p,∀s:ℕ,Funds p m b s (child z i) → Tail p m s (child z i)):
    Tail p (m+1) q z:=by
  rintro (_|k)
  · exact at_zero P
  have E (i:ZMod p):Rise p m z i:=(rise_iff H.lip V).mpr (no_second H.lip H.free A i)
  rw [many_step]
  simp only [ite_eq_left (E _),pow_succ' _ k,pow_succ' p (m+1),mul_assoc]
  apply Nat.mul_le_mul_left
  obtain ⟨i,U⟩:=one_free H O A b
  rw [mul_sum,←sum_erase_add _ _ (mem_univ i)]
  have B:=sum_le_card_nsmul (univ.erase i)
    (fun j:ZMod p=>p^k*many p m (child z j) k) (p^(m+1)*trials p (q-1) k)
    (fun j J=>Y j _ (F.charged (U j (mem_erase.mp J).1)) k)
  rw [smul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,ZMod.card] at B
  apply (Nat.add_le_add B (Y i _ (F.down H.lip i) k)).trans
  rw [trials]
  exact le_of_eq (by ring)

theorem Tail.flat (H:Feasible p (m+2) n z) (V:¬Quiet p (m+2) z)
    (A:¬Active (root p z)) (F:Funds p (m+1) b q z) (P:0<q)
    (Y:∀i:ZMod p,∀s:ℕ,Funds p m b s (child z i) → Tail p m s (child z i)):
    Tail p (m+1) q z:=by
  rintro (_|k)
  · exact at_zero P
  rw [many_step,mul_sum,show p^(m+1+1)*trials p q (k+1)=
      ∑_i:ZMod p,p^(m+1)*trials p q (k+1) by
        rw [sum_const,card_univ,ZMod.card,smul_eq_mul,pow_succ' _ (m+1),mul_assoc]]
  apply sum_le_sum
  intro i _
  split
  next R=>
    rw [pow_succ',mul_assoc]
    apply (Nat.mul_le_mul_left p (Y i _ (F.charged (pay_flat H V A R b)) k)).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (all_pay q k)
  exact Y i _ (F.down H.lip i) _

end Jump

end Torus.Chain.Canopy
