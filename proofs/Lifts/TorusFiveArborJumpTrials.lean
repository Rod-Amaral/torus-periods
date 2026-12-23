import TorusFiveArborJumpFunds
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

theorem one_free (H:Feasible p (m+2) n z) (O:2<p) (A:Active (root p z)) (b:ℕ):
    ∃i:ZMod p,∀j:ZMod p,j≠i → Toll p m b z j:=by
  have E (i:ZMod p) (L:¬Toll p m b z i):rowSize (root p z) i=1:=by
    have B:Torus.Square.part (root p z) i={i}:=by
      ext l
      rw [mem_singleton,Torus.Square.mem_part]
      exact ⟨fun U=>Classical.byContradiction fun N=>L (fun _ X=>waste_active H A N U X b),
        fun u=>by rw [u]⟩
    rw [rowSize,B,card_singleton]
  by_cases R:∃i:ZMod p,¬Toll p m b z i
  · obtain ⟨i,U⟩:=R
    exact ⟨i,fun j N=>Classical.byContradiction fun V=>N (H.oblique.singleton O (E j V) (E i U))⟩
  push Not at R
  exact ⟨0,fun j _=>R j⟩

def trials (p:ℕ):ℕ→ℕ→ℕ
  | q,0=>if 0<q then 1 else 0
  | q,k+1=>trials p q k+(p-1)*trials p (q-1) k

omit [Fact p.Prime] in
theorem trials_le (L:q≤b):trials p q k≤trials p b k:=by
  induction k generalizing q b with
  | zero=>rw [trials,trials];split_ifs <;>omega
  | succ k ih=>
    simp only [trials]
    exact Nat.add_le_add (ih L) (Nat.mul_le_mul_left _ (ih (Nat.sub_le_sub_right L _)))

theorem all_pay (q k:ℕ):p*trials p (q-1) k≤trials p q (k+1):=by
  have R:=trials_le (p:=p) (k:=k) (Nat.sub_le q 1)
  rw [trials,Nat.sub_mul,one_mul]
  have V:=Nat.le_mul_of_pos_left (trials p (q-1) k) (prime p).pos
  omega

noncomputable def many (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (k:ℕ) :=
  ((range (p^(m+1))).filter fun x=>k≤steps p m z x).card

theorem many_step (m k:ℕ) (z:ℕ→ℤ):
    many p (m+1) z (k+1)=∑i:ZMod p,
      if Rise p m z i then many p m (child z i) k else many p m (child z i) (k+1):=by
  simp only [many,card_filter]
  rw [sum_digits p (m+1)]
  apply sum_congr rfl
  intro i _
  by_cases R:Rise p m z i
  · simp [at_put,R,Nat.add_comm 1]
  simp [at_put,R]

theorem many_cut (L:Lip p z) (Q:Quiet p (m+1) z):
    many p m z k=many p m (Torus.Tree.cut p (m+1) z) k:=by
  simp only [many,same_cut L Q]

end Jump

end Torus.Chain.Canopy
