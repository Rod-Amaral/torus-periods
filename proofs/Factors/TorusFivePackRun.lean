import TorusFivePackTake
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}

def extent (h:ℕ) : ℕ → ℕ
  | 0 => h
  | n+1 => extent (h+span h) n

def stream (p h:ℕ) (u:ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => piece h (span h) u + (p:ℤ)*stream p (h+span h) u n

def dataPoint (t h n:ℕ) (i:Group a p) : Point :=
  (col i,stream p h (Cell a t i) n)

def packed (t n:ℕ) (i:Group a p) : Point :=
  component p (col i) i.1.val (stream p 0 (Cell a t i) n)

variable {i m o:Group a p}

theorem read_stream (odd:Nat.Coprime 2 p) (big:p≤2^t) (im:i≠m) (io:i≠o) (mo:m≠o)
    (e:i.1=m.1) (f:i.1=o.1) (B:OnGrid t i m o)
    (g:Agree h (Cell a t i) (Cell a t m) (Cell a t o))
    (L:Flat (↑p) ((p:ℤ)^n) (dataPoint t h n i) (dataPoint t h n m) (dataPoint t h n o)) :
    Agree (extent h n) (Cell a t i) (Cell a t m) (Cell a t o) := by
  induction n generalizing h with
  | zero => exact g
  | succ n ih =>
    let F (i:Group a p) := stream p (h+span h) (Cell a t i) n
    let P (i:Group a p) := component p (col i) (atBit t h i) (F i)
    have E (u:Group a p) : dataPoint t h (n+1) u=P u := by
      simp only [dataPoint,stream,P,component,F,atBit]
    rw [E,E,E] at L
    have d := integer_test odd big g (take_digit L)
    have next := agree_piece big im io mo e f B g d
    exact ih next (strip_digit (Nat.zero_le _ |>.trans_lt i.2.2.isLt) L
      (piece_same next.1).symm (piece_same next.2).symm)

theorem agree_start (ha:0<a) (big:p≤2^t) (im:i≠m) (io:i≠o) (mo:m≠o)
    (B:OnGrid t i m o)
    (L:Flat (↑p) ((p:ℤ)^(n+1)) (packed t n i) (packed t n m) (packed t n o))
    (e:i.1=m.1) : i.1=o.1 := by
  by_contra no
  have x := i.1.isLt
  have y := o.1.isLt
  have ne : i.1.val≠o.1.val := fun h => no (Fin.ext h)
  have pay := take_digit L
  simp only [area,←e,sub_self,zero_mul,sub_zero] at pay
  have dv : (p:ℤ)∣(col m:ℤ)-col i := by
    rcases (show (o.1.val:ℤ)-i.1.val=1 ∨ (o.1.val:ℤ)-i.1.val= -1 by omega) with u|u <;>
      rw [u] at pay <;> simpa only [mul_neg_one,mul_one,dvd_neg] using pay
  have eq : col i=col m :=
    (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr dv)).eq_of_lt_of_lt i.2.2.isLt m.2.2.isLt
  have z := (guard ha big im io mo B eq 1 (by omega) (by
    rw [letter,letter,←e,pack_diff]
    simp)).2
  have c := mod_nat.mp z
  rw [pow_one] at c
  exact ne ((starts i.1.isLt).symm.trans (Eq.trans c (starts o.1.isLt)))

#print axioms read_stream
#print axioms agree_start
end Torus.Interleave
