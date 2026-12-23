import TorusFiveStackMain
import TorusFiveFirstLeast
import TorusFiveStretchWidth
namespace Torus.Stack
open Finset Strips
open scoped Classical
variable {a b c d m n p q : ℕ} {I : Type} [Fintype I] {f : I→Point}


variable {l:List ℕ}
open Distribution

def Mandatory (a b : ℕ) := ∀ n:ℕ, 0<n → tau a n=2*a → b∣n

theorem mandatory_prime (hp:p.Prime) (odd:2<p) : Mandatory p (p^2) := by
  intro n hn h
  have E := (formula_period _ hp.one_lt).1.1
  rw [formula_odd_prime p hp odd] at E
  have red := E.reduce hp.one_lt hn
  obtain ⟨j,_,hj⟩:=(Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right n (p^2))
  rw [h,hj] at red
  have u := (power_full_iff (b:=j) hp Nat.one_pos)
  rw [pow_one,formula_odd_prime p hp odd,Nat.factorization_pow_self hp] at u
  exact (pow_dvd_pow p (u.mp red.symm)).trans (hj ▸ Nat.gcd_dvd_left n (p^2))

theorem Mandatory.mul (h:Mandatory a b) (g:Mandatory c d) (ha:0<a) (hc:0<c)
    (co:b.Coprime d) : Mandatory (a*c) (b*d) := by
  intro n hn eq
  have x:=h n hn (full_dvd_width ha hn hc eq)
  rw [mul_comm a c] at eq
  exact co.mul_dvd_of_dvd_of_dvd x (g n hn (full_dvd_width hc hn ha eq))

theorem Basis.floor (B:Basis a b) (H:Mandatory a b) (ord:Ordered l) :
    Mandatory (a*l.prod) (b*l.prod^2) := by
  induction l with
  | nil => simpa using H
  | cons p l ih =>
    rw [Ordered] at ord
    obtain ⟨hp,big,lt,tail⟩:=ord
    rw [width_cons,height_cons]
    have co:=(B.join tail hp big lt).1.of_dvd_left (dvd_mul_left (b*l.prod^2) (a*l.prod))
    exact (ih tail).mul (mandatory_prime hp (by omega)) (Nat.mul_pos B.width tail.pos)
      hp.pos (co.pow_right 2)

theorem Mandatory.first (h:Mandatory a b) (ha:1<a) (hb:0<b) :
    firstFull a=b ↔ tau a b=2*a := by
  have H:=first_least ha
  have U:=le_antisymm (tau_bound _ _) ((tau_isGreatest ha H.1.1).2 H.1.2)
  constructor
  · intro e
    rwa [←e]
  intro eq
  exact le_antisymm (H.2 ⟨hb,eq ▸ (tau_isGreatest ha hb).1⟩)
    (Nat.le_of_dvd H.1.1 (h _ H.1.1 U))

theorem Mandatory.heights (h:Mandatory a b) (ha:1<a) (hb:0<b)
    (eq:tau a b=2*a) (hn:0<n) : HasSet a n (2*a) ↔ b∣n := by
  constructor
  · exact fun g=>h n hn (le_antisymm (tau_bound _ _) ((tau_isGreatest ha hn).2 g))
  intro d
  have le:= mono_height ha hb d
  rw [eq] at le
  exact (le_antisymm (tau_bound _ _) le) ▸ (tau_isGreatest ha hn).1

theorem Basis.first_iff (B:Basis a b) (H:Mandatory a b) (ord:Ordered l)
    (big:1<a*l.prod) :
    firstFull (a*l.prod)=b*l.prod^2 ↔ Spaced a l :=
  ((B.floor H ord).first big (Nat.mul_pos B.height (Nat.pow_pos ord.pos))).trans
    (B.test_iff ord)

theorem Basis.heights (B:Basis a b) (H:Mandatory a b) (ord:Ordered l)
    (big:1<a*l.prod) (sp:Spaced a l) (hn:0<n) :
    HasSet (a*l.prod) n (2*(a*l.prod)) ↔ b*l.prod^2∣n :=
  (B.floor H ord).heights big (Nat.mul_pos B.height (Nat.pow_pos ord.pos))
    ((B.test_iff ord).mpr sp) hn

#print axioms Basis.first_iff
#print axioms Basis.heights
end Torus.Stack
