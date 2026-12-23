import TorusFiveQuadFull
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}
variable {i m o:Group a p}

def prefix4 (t l:ℕ) (i:Group a p) (k:ℕ) : ℕ→ℤ
  | 0 => stream p (2*k-1) (Cell a t i) l
  | n+1 => chip t k i + (p:ℤ)*prefix4 t l i (k+1) n

def before4 (t k n l:ℕ) (i:Group a p):Point:=(col i,prefix4 t l i k n)

theorem prefixed (cop:Nat.Coprime 6 p) (big:p≤2^t) (im:i≠m) (io:i≠o) (mo:m≠o)
    (B:OnGrid t i m o)
    (all:Agree (2*k) (vertical t i) (vertical t m) (vertical t o))
    (L:Flat (↑p) ((p:ℤ)^(l+n)) (before4 t k n l i) (before4 t k n l m) (before4 t k n l o)):
    Agree (2*(k+n)) (vertical t i) (vertical t m) (vertical t o) ∧
    Flat (↑p) ((p:ℤ)^l) (dataPoint t (2*(k+n)-1) l i) (dataPoint t (2*(k+n)-1) l m)
      (dataPoint t (2*(k+n)-1) l o):=by
  induction n generalizing k with
  | zero=>exact ⟨all,by simpa only [dataPoint,before4,Nat.add_zero,prefix4] using L⟩
  | succ n ih=>
    have h (u:Group a p):before4 t k (n+1) l u=component p (col u) (chip t k u)
        (prefix4 t l u (k+1) n):=by simp only [before4,prefix4,component]
    rw [h,h,h,←Nat.add_assoc] at L
    have d:=gain_two cop big im io mo B all (take_digit L)
    rw [show k+(n+1)=k+1+n by omega]
    apply ih d
    rw [show 2*(k+1)=2*k+2 by omega] at d
    exact strip_digit (Nat.zero_le _ |>.trans_lt i.2.2.isLt) L
      (piece_same d.1).symm (piece_same d.2).symm


#print axioms prefixed
end Torus.Interleave
