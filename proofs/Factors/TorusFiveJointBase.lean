import TorusFivePackRange
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}

def tail (q:ℕ) (A:ℕ×ℕ) := (A.1/q,A.2/q)
def common (q k:ℕ) (A B:ℕ×ℕ) :=
  (q:ℤ)^k∣(B.1:ℤ)-A.1 ∧ (q:ℤ)^k∣(B.2:ℤ)-A.2

def row (q:ℕ) (A:ℕ×ℕ) :=
  digit q (A.1%q)+(q:ℤ)^2*(A.2%q:ℕ)
def side (q:ℕ) (A:ℕ×ℕ) :=
  (↑(A.1%q):ℤ)+(q:ℤ)*digit q (A.2%q)

def main (q:ℕ) : ℕ→(ℕ×ℕ)→ℤ
  | 0,_ => 0
  | a+1,A => row q A+(q:ℤ)^3*main q a (tail q A)

def aux (q:ℕ) : ℕ→(ℕ×ℕ)→ℤ
  | 0,_ => 0
  | b+1,A => side q A+(q:ℤ)^4*aux q b (tail q A)

def chart (q a:ℕ) (A:ℕ×ℕ) : Point := (A.1,main q a A)
def Sheet (q a:ℕ) (A B C:ℕ×ℕ) :=
  Flat ((q:ℤ)^a) ((q:ℤ)^(3*a-2)) (chart q a A) (chart q a B) (chart q a C)
def Trace (q b:ℕ) (A B C:ℕ×ℕ) :=
  area A.2 B.2 C.2 (aux q b A) (aux q b B) (aux q b C)=0

theorem Trace.rotate (u:Trace q b A B C) : Trace q b B C A := by
  unfold Trace area at *
  linear_combination u

theorem common.low (c:common q (k+1) A B) :
    A.1%q=B.1%q ∧ A.2%q=B.2%q := by
  have v {x y:ℕ} (e:(q:ℤ)^(k+1)∣(y:ℤ)-x) : x%q=y%q :=
    (mod_nat.mp e).of_dvd (dvd_pow_self _ (Nat.succ_ne_zero k))
  exact ⟨v c.1,v c.2⟩

theorem next_digit {x y:ℕ} (hq:0<q) (e:x%q=y%q) :
    (q:ℤ)^(k+1)∣(y:ℤ)-x ↔ (q:ℤ)^k∣(↑(y/q):ℤ)-↑(x/q) := by
  rw [diff_digit e.symm,pow_succ',Int.mul_dvd_mul_iff_left (by positivity)]

theorem common.down (c:common q (k+1) A B) (hq:0<q) :
    common q k (PairCode.tail q A) (PairCode.tail q B) :=
  ⟨(next_digit hq c.low.1).mp c.1,(next_digit hq c.low.2).mp c.2⟩

theorem common.back (hq:0<q) (x:A.1%q=B.1%q) (y:A.2%q=B.2%q)
    (c:common q k (tail q A) (tail q B)) : common q (k+1) A B :=
  ⟨(next_digit hq x).mpr c.1,(next_digit hq y).mpr c.2⟩

theorem common.big (c:common q k A B) (hq:0<q) (a:ℕ) :
    (q:ℤ)^(3*k)∣main q a B-main q a A := by
  induction k generalizing A B a with
  | zero => simp
  | succ k ih =>
    cases a with
    | zero => simp [main]
    | succ a =>
      have e : row q B=row q A := by simp [row,c.low.1,c.low.2]
      rw [main,main,e,add_sub_add_left_eq_sub,←mul_sub,Nat.mul_succ,add_comm,pow_add]
      exact mul_dvd_mul_left _ (ih (c.down hq) _)

theorem common.small (c:common q k A B) (hq:0<q) (b:ℕ) :
    (q:ℤ)^(4*k)∣aux q b B-aux q b A := by
  induction k generalizing A B b with
  | zero => simp
  | succ k ih =>
    cases b with
    | zero => simp [aux]
    | succ b =>
      have e : side q B=side q A := by simp [side,c.low.1,c.low.2]
      rw [aux,aux,e,add_sub_add_left_eq_sub,←mul_sub,Nat.mul_succ,add_comm,pow_add]
      exact mul_dvd_mul_left _ (ih (c.down hq) _)

#print axioms common.big
#print axioms common.small
end Torus.PairCode
