import TorusFiveJointRun
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

def pre (q p t:ℕ) (A:ℕ×ℕ) (X:ℤ) :=
  expand p (A.1%q) (expand p (A.2%q) X t) t

theorem Link.peel (H:Link q a p k r s w A B C) (hq:q.Prime) (odd:2<q) (size:q≤2^t)
    (L:channel p (t+(t+m)) r s w (pre q p t A X) (pre q p t B Y) (pre q p t C Z)) :
    Link q (a-1) p (k+1) r s w (tail q A) (tail q B) (tail q C) ∧ channel p m r s w X Y Z := by
  have sm (i:ℕ) : i%q<2^t := (Nat.mod_lt i hq.pos).trans_le size
  obtain ⟨e,f,v⟩ := read_binary H.hr H.hs H.hw (sm A.1) (sm B.1) (sm C.1)
    (H.x_rule hq odd) (H.rotate.x_rule hq odd) (H.rotate.rotate.x_rule hq odd) L
  obtain ⟨u,g,z⟩ := read_binary H.hr H.hs H.hw (sm A.2) (sm B.2) (sm C.2)
    (H.y_rule hq odd e) (H.rotate.y_rule hq odd (e.symm.trans f))
    (H.rotate.rotate.y_rule hq odd f.symm) v
  exact ⟨H.next hq.pos ⟨one_dvd e,one_dvd u⟩ ⟨one_dvd f,one_dvd g⟩,z⟩

def sequence (q p t n k:ℕ) (A:ℕ×ℕ) : ℕ→ℤ
  | 0 => fast q p k A n
  | d+1 => pre q p t A (sequence q p t n (k+1) (tail q A) d)

theorem Link.exhaust (H:Link q a p k r s w A B C) (hq:q.Prime) (odd:2<q)
    (cop:Nat.Coprime q p) (size:q≤2^t) (large:p≤q^(width (k+d) n))
    (L:channel p (2*t*d+n) r s w (sequence q p t n k A d)
      (sequence q p t n k B d) (sequence q p t n k C d)) : False := by
  induction d generalizing A B C a k with
  | zero =>
    rw [mul_zero,zero_add] at L
    exact H.fast_end hq odd cop large L
  | succ d ih =>
    rw [show 2*t*(d+1)+n=t+(t+(2*t*d+n)) by ring,sequence,sequence,sequence] at L
    obtain ⟨S,G⟩ := H.peel hq odd size L
    rw [show k+(d+1)=k+1+d by omega] at large
    exact ih S large G

#print axioms Link.exhaust
end Torus.PairCode
