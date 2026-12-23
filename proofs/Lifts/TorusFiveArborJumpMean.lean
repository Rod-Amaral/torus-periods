import TorusFiveArborJumpEvent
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

noncomputable def total (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ):ℕ:=
  ∑x∈range (p^(m+1)),steps p m z x

noncomputable def movers (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ):=univ.filter (Rise p m z)
noncomputable def charged (p m b:ℕ) [Fact p.Prime] (z:ℕ→ℤ):=univ.filter (Toll p m b z)

theorem split_total (m:ℕ) (z:ℕ→ℤ):
    total p (m+1) z=(movers p m z).card*p^(m+1)+∑i:ZMod p,total p m (child z i):=by
  rw [total,sum_digits]
  simp only [at_put,sum_add_distrib,sum_const,card_range,smul_eq_mul,total,movers,
    card_filter,sum_mul,mul_comm (p^(m+1))]

theorem rate (H:Feasible p (m+2) n z) (O:2<p) (V:¬Quiet p (m+2) z) (b:ℕ):
    (p-1)*(movers p m z).card≤p*(charged p m b z).card:=by
  by_cases A:Active (root p z)
  · obtain ⟨i,U⟩:=one_free H O A b
    have B:univ.erase i⊆charged p m b z:=by
      intro j J
      exact mem_filter.mpr ⟨mem_univ _,U j (mem_erase.mp J).1⟩
    have X:=card_le_card B
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at X
    have E:=card_le_univ (movers p m z)
    rw [ZMod.card] at E
    rw [mul_comm (p-1)]
    exact Nat.mul_le_mul E X
  have B:movers p m z⊆charged p m b z:=by
    intro i I
    exact mem_filter.mpr ⟨mem_univ _,pay_flat H V A (mem_filter.mp I).2 b⟩
  exact Nat.mul_le_mul (Nat.sub_le _ _) (card_le_card B)

def Mean (p m q:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  (p-1)*total p m z≤p*(q-1)*p^(m+1)

theorem one_child (O:2<p) (H:Feasible p (m+1) (m+1+(b+1)) (child z I))
    (L:Lip p z) (F:Funds p (m+1) b q z) (Y:∀s,Funds p m b s (child z I) → Mean p m s (child z I)):
    (p-1)*total p m (child z I)+(if Toll p m b z I then 1 else 0)*(p*p^(m+1))≤
      p*(q-1)*p^(m+1):=by
  split
  next T=>
    have V:=F.charged T
    have W:=V.pos O H
    have A:=Y _ V
    unfold Mean at A
    rw [one_mul]
    apply (Nat.add_le_add_right A _).trans
    rw [←add_mul,←Nat.mul_succ,show (q-1-1).succ=q-1 by omega]
  next=>simpa [Mean] using Y _ (F.down L I)

end Jump

end Torus.Chain.Canopy
