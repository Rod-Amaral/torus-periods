import TorusFiveQuadLink
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}
variable {i m o:Group a p}

theorem gain_one (cop:Nat.Coprime 6 p) (big:p≤2^t) (im:i≠m)
    (B:OnGrid t i m o)
    (all:Agree (2*k) (vertical t i) (vertical t m) (vertical t o))
    (near:(2:ℤ)^(2*k+1)∣vertical t m-vertical t i)
    (d:Checks t k i m o) : Agree (2*k+1) (vertical t i) (vertical t m) (vertical t o):=by
  refine ⟨near,?_⟩
  by_contra no
  have u:=first_pair big B near ⟨all.2,no⟩
  exact no ((pow_dvd_pow _ (Nat.le_succ (2*k+1))).trans (two_more cop big im B all u d).2)

theorem gain_two (cop:Nat.Coprime 6 p) (big:p≤2^t) (im:i≠m) (io:i≠o) (mo:m≠o)
    (B:OnGrid t i m o)
    (all:Agree (2*k) (vertical t i) (vertical t m) (vertical t o))
    (d:Checks t k i m o) : Agree (2*(k+1)) (vertical t i) (vertical t m) (vertical t o):=by
  have g : Agree (2*k+1) (vertical t i) (vertical t m) (vertical t o):=by
    rcases all.pair with f|f|f
    · exact gain_one cop big im B all f d
    · exact (gain_one cop big mo B.rotate all.rotate f d.rotate).rotate.rotate
    exact (gain_one cop big io.symm B.rotate.rotate all.rotate.rotate f d.rotate.rotate).rotate
  rw [show 2*(k+1)=2*k+2 by omega]
  rcases g.pair with f|f|f
  · exact two_more cop big im B all f d
  · exact (two_more cop big mo B.rotate all.rotate f d.rotate).rotate.rotate
  exact (two_more cop big io.symm B.rotate.rotate all.rotate.rotate f d.rotate.rotate).rotate

def digits4 (t:ℕ) (i:Group a p) (k:ℕ) : ℕ→ℤ
  | 0 => 0
  | n+1 => chip t k i + (p:ℤ)*digits4 t i (k+1) n

def coded4 (t k n:ℕ) (i:Group a p):Point:=(col i,digits4 t i k n)

theorem gain_all (cop:Nat.Coprime 6 p) (big:p≤2^t) (im:i≠m) (io:i≠o) (mo:m≠o)
    (B:OnGrid t i m o)
    (all:Agree (2*k) (vertical t i) (vertical t m) (vertical t o))
    (L:Flat (↑p) ((p:ℤ)^n) (coded4 t k n i) (coded4 t k n m) (coded4 t k n o)):
    Agree (2*(k+n)) (vertical t i) (vertical t m) (vertical t o):=by
  induction n generalizing k with
  | zero=>exact all
  | succ n ih=>
    have h (u:Group a p):coded4 t k (n+1) u=component p (col u) (chip t k u)
        (digits4 t u (k+1) n):=by simp only [coded4,digits4,component]
    rw [h,h,h] at L
    have d:=gain_two cop big im io mo B all (take_digit L)
    rw [show k+(n+1)=k+1+n by omega]
    apply ih d
    rw [show 2*(k+1)=2*k+2 by omega] at d
    exact strip_digit (Nat.zero_le _ |>.trans_lt i.2.2.isLt) L
      (piece_same d.1).symm (piece_same d.2).symm

#print axioms gain_two
#print axioms gain_all
end Torus.Interleave
