import TorusFiveArborPackCap
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

/-- Smallest size that can require n root labels with a remaining digits. -/
def threshold (p:ℕ):ℕ→ℕ→ℕ
  | 0,n=>n
  | a+1,n=>threshold p a n+(p-1)*threshold p a (n-1)

omit [Fact p.Prime] in
theorem step (p a n:ℕ):threshold p (a+1) n=threshold p a n+(p-1)*threshold p a (n-1):=by
  rw [threshold]

omit [Fact p.Prime] in
theorem empty (p a:ℕ):threshold p a 0=0:=by
  induction a with
  | zero=>rfl
  | succ a ih=>simp [threshold,ih]

omit [Fact p.Prime] in
theorem first (p a:ℕ):threshold p a 1=1:=by
  induction a with
  | zero=>rfl
  | succ a ih=>simp [threshold,empty,ih]

omit [Fact p.Prime] in
theorem second (p a:ℕ):threshold p a 2=2+a*(p-1):=by
  induction a with
  | zero=>simp [threshold]
  | succ a ih=>simp [threshold,first,ih,Nat.succ_mul,add_assoc]

omit [Fact p.Prime] in
theorem increasing (p a:ℕ):StrictMono (threshold p a):=by
  induction a with
  | zero=>intro i j h;exact h
  | succ a ih=>
    intro i j h
    rw [step,step]
    exact Nat.add_lt_add_of_lt_of_le (ih h) (Nat.mul_le_mul_left _
      (ih.monotone (Nat.sub_le_sub_right h.le 1)))

theorem rounded (f:ZMod p→ℕ) (Q:n*p<∑i,f i):
    threshold p (a+1) (n+1)≤∑i,threshold p a (f i):=by
  induction a generalizing f n with
  | zero=>
    rw [threshold]
    simp only [threshold,Nat.add_sub_cancel]
    have:0<p:=(prime p).pos
    rw [Nat.sub_mul,one_mul,mul_comm p]
    have:=Nat.le_mul_of_pos_right n this
    omega
  | succ a ih=>
    rw [threshold]
    simp only [step p a,sum_add_distrib,←mul_sum]
    apply Nat.add_le_add (ih _ Q)
    apply Nat.mul_le_mul_left
    cases n with
    | zero=>simp [empty]
    | succ n=>
      apply ih (fun i=>f i-1)
      have V:(∑i,f i)≤∑i,(f i-1+1):=sum_le_sum (fun i _=>by omega)
      rw [sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_one] at V
      rw [Nat.succ_mul] at Q
      exact Nat.lt_of_add_lt_add_right (Q.trans_le V)

theorem lower_size (S:Finset ι) (cols:ι→ℤ):
    threshold p a (need p a S cols)≤S.card:=by
  induction a generalizing S cols with
  | zero=>exact le_rfl
  | succ a ih=>
    cases K:need p (a+1) S cols with
    | zero=>rw [empty];exact Nat.zero_le _
    | succ n=>
      have B:n<need p (a+1) S cols:=by omega
      rw [need,←not_le,ceil_iff,not_le] at B
      apply (rounded (a:=a) _ B).trans
      apply (sum_le_sum (fun r _=>ih (child p S cols r) (tail p cols))).trans
      simp [Branch.child,sum_card_fiberwise_eq_card_filter]

#print axioms rounded
#print axioms lower_size

end Packing

end Torus.Compression
