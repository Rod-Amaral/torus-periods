import TorusFiveGlobalDummy
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

variable {i v f:Tag q a p}

theorem decode_fake (big:p≤2^t) (e:i.1=v.1)
    (u:(2:ℤ)^h∣fake t v - fake t i) :
    (2:ℤ)^(h/2)∣((loc v).2:ℤ)-(loc i).2 ∧ label (h/2) i=label (h/2) v := by
  have eq : (2:ℤ)^(h/2)∣((loc v).2:ℤ)-(loc i).2 :=
    (unpack_bits (toy i).2.1.isLt (toy v).2.1.isLt
      (i.2.2.isLt.trans_le big) (v.2.2.isLt.trans_le big) u).2
  have same : (loc i).2%2^(h/2)=(loc v).2%2^(h/2) := mod_nat.mp eq
  exact ⟨eq,by rw [label,label,same,e]⟩

theorem reveal (hq:0<q) (H:shownAt l d i v f)
    (e:label d i=label d v) (g:label d i=label d f) :
    Sheet q a (loc i) (loc v) (loc f) := by
  rw [shownAt,pow_add] at H
  conv at H => arg 1;rw [←one_mul ((q:ℤ)^a)]
  apply shrink one_ne_zero (show (q:ℤ)^l≠0 by positivity) H
  all_goals simp only [marked,chart,←e,←g,one_mul,add_sub_add_left_eq_sub,mul_sub]

def nextLayer (q p n:ℕ) (A:ℕ×ℕ) : ℤ :=
  aux q 4 A+(p:ℤ)*fast q p 4 (shift q 4 A) n

theorem read_next (hq:q.Prime) (odd:2<q) (cop:Nat.Coprime q p) (cop₂:Nat.Coprime 2 p)
    (H:Link q a p 0 A.2 B.2 C.2 A B C) (range:q^16≤2^d)
    (v:(2:ℤ)^d∣(B.2:ℤ)-A.2) (u:(2:ℤ)^d∣(C.2:ℤ)-A.2) (large:p≤q^(width 4 n))
    (O:channel p (n+1) A.2 B.2 C.2 (nextLayer q p n A) (nextLayer q p n B) (nextLayer q p n C)) :
    False := by
  have hi (A:ℕ×ℕ) : aux q 4 A ≤ (2:ℤ)^d :=
    (aux_bound hq 4 A).2.le.trans (by exact_mod_cast range)
  unfold nextLayer at O
  have test : Trace q 4 A B C :=
    area_zero cop₂ H.hr H.hs H.hw (aux_bound hq 4 A).1 (aux_bound hq 4 B).1 (aux_bound hq 4 C).1
      (hi A) (hi B) (hi C) v u (take_digit O)
  obtain ⟨x,y⟩ := H.toBoard.read hq odd test
  exact (H.fall hq.pos x y).fast_end hq odd cop large
    (strip_digit ((Nat.zero_le _).trans_lt H.hr) O (x.out hq.pos) (y.out hq.pos))

#print axioms read_next
end Torus.PairCode
