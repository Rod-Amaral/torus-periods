import TorusFiveJointLimit
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

def shift (q:ℕ) : ℕ→(ℕ×ℕ)→ℕ×ℕ
  | 0,A => A
  | b+1,A => shift q b (tail q A)

theorem common.out (v:common q b A B) (hq:0<q) : aux q b A=aux q b B := by
  induction b generalizing A B with
  | zero => rfl
  | succ b ih =>
    have e : side q B=side q A := by simp [side,v.low.1,v.low.2]
    rw [aux,aux,e,ih (v.down hq)]

theorem Link.fall (H:Link q a p k r s w A B C) (hq:0<q)
    (v:common q b A B) (u:common q b A C) :
    Link q (a-b) p (k+b) r s w (shift q b A) (shift q b B) (shift q b C) := by
  induction b generalizing A B C k a with
  | zero => exact H
  | succ b ih =>
    have sm {V:ℕ×ℕ} (e:common q (b+1) A V) : common q 1 A V :=
      ⟨one_dvd e.low.1,one_dvd e.low.2⟩
    rw [show a-(b+1)=a-1-b by omega,show k+(b+1)=k+1+b by omega]
    exact ih (H.next hq (sm v) (sm u)) (v.down hq) (u.down hq)

def width (k:ℕ) : ℕ→ℕ
  | 0 => k
  | n+1 => width (k+k/4) n

def fast (q p k:ℕ) (A:ℕ×ℕ) : ℕ→ℤ
  | 0 => 0
  | n+1 => aux q (k/4) A+(p:ℤ)*fast q p (k+k/4) (shift q (k/4) A) n

theorem Link.fast_end (H:Link q a p k r s w A B C) (hq:q.Prime) (odd:2<q)
    (cop:Nat.Coprime q p) (large:p≤q^(width k n))
    (L:channel p n r s w (fast q p k A n) (fast q p k B n) (fast q p k C n)) : False := by
  induction n generalizing A B C a k with
  | zero => exact H.endAt hq odd large
  | succ n ih =>
    let F (A:ℕ×ℕ) := fast q p (k+k/4) (shift q (k/4) A) n
    have d : (p:ℤ)∣area r s w (aux q (k/4) A) (aux q (k/4) B) (aux q (k/4) C) := by
      rw [fast,fast,fast] at L
      exact take_digit (n:=n) (X:=F A) (Y:=F B) (Z:=F C) L
    have v := H.integer hq cop (by omega) d
    obtain ⟨u,u'⟩ := H.toBoard.read hq odd v
    rw [fast,fast,fast] at L
    apply ih (H.fall hq.pos u u') large
    exact strip_digit (X:=F A) (Y:=F B) (Z:=F C)
      (Nat.zero_le _ |>.trans_lt H.hr) L (u.out hq.pos) (u'.out hq.pos)

#print axioms Link.fast_end
end Torus.PairCode
