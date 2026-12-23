import TorusFiveArborSumStrict
import TorusFiveArborSumPeriod
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]

abbrev Word (p k:ℕ):=Fin k→ZMod p

def number {p:ℕ} [Fact p.Prime]:{k:ℕ}→Word p k→ℕ
  | 0,_=>0
  | k+1,x=>(x 0).val*p^k+number (fun i=>x i.succ)

variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

def append (α:ZMod p) (x:Word p k):Word p (k+1):=Fin.cons α x

@[simp] theorem digits (α:ZMod p) (x:Word p k):
    number (append α x)=α.val*p^k+number x:=by simp [number,append]

theorem below (x:Word p k):number x<p^k:=by
  induction k with
  | zero=>simp [number]
  | succ k ih=>
    rw [number,pow_succ']
    have A:=(x 0).val_lt
    have B:=Nat.mul_le_mul_right (p^k) A
    rw [Nat.succ_mul] at B
    exact lt_of_lt_of_le (Nat.add_lt_add_left (ih _) _) B

theorem smaller (x y:Word p k):
    number x<number y ↔ ∃i:Fin k,(x i).val<(y i).val ∧ ∀j< i,x j=y j:=by
  induction k with
  | zero=>simp [number]
  | succ k ih=>
    let X:Word p k:=fun i=>x i.succ
    let Y:Word p k:=fun i=>y i.succ
    rw [number,number]
    change (x 0).val*p^k+number X<(y 0).val*p^k+number Y ↔ _
    have P {u v:ZMod p} {s t:Word p k} (H:u.val<v.val):
        u.val*p^k+number s<v.val*p^k+number t:=by
      have B:=Nat.mul_le_mul_right (p^k) H
      rw [Nat.succ_mul] at B
      have:=below s
      omega
    constructor
    · intro H
      rcases lt_trichotomy (x 0).val (y 0).val with L|L|L
      · exact ⟨0,L,fun j J=>False.elim ((Fin.not_lt_zero j) J)⟩
      · rw [L] at H
        obtain ⟨i,U,V⟩:=(ih X Y).mp (by omega)
        refine ⟨i.succ,U,?_⟩
        intro j J
        cases j using Fin.cases with
        | zero=>exact ZMod.val_injective p L
        | succ j=>exact V j (Fin.succ_lt_succ_iff.mp J)
      exact False.elim ((P L).not_ge H.le)
    rintro ⟨i,U,V⟩
    cases i using Fin.cases with
    | zero=>exact P U
    | succ i=>
      have B:=(ih X Y).mpr ⟨i,U,fun j J=>V _ (Fin.succ_lt_succ_iff.mpr J)⟩
      rw [V 0 (Fin.succ_pos i)]
      omega

#print axioms smaller

end Torus.Compression.Sums
