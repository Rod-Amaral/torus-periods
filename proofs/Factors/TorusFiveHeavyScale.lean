import TorusFiveHeavyToll

/-! Follow a heavy branch through *both* coordinate digits. -/
namespace Torus.PrimeBudget
open Finset
variable {p a k j h m : ℕ} {S T : Finset (Fin k)} {f : Fin k → Point}

theorem scale (hp : 0<p) (a n : ℕ) (hn : a≤n) :
    p^a ≤ extra p n (p^(a+1))+p^(a/2) := by
  induction a using Nat.strong_induction_on generalizing n with
  | ind a ih =>
    match a,n with
    | 0,n => simp
    | 1,0 => omega
    | 1,n+1 =>
      rw [extra, Nat.div_self (pow_pos hp 2),mul_one]
      simp only [pow_one, show 1/2=0 by rfl, pow_zero]
      omega
    | a+2,0 => omega
    | a+2,n+1 =>
      have lo := Nat.mul_le_mul_left p (ih a (by omega) n (by omega))
      have e : p^(a+2+1)/p^2=p^(a+1) := by
        rw [show a+2+1=a+1+2 by omega,pow_add,Nat.mul_div_cancel _ (pow_pos hp 2)]
      rw [extra,e,show (a+2)/2=a/2+1 by omega,pow_succ' p (a/2),pow_succ' p (a+1)]
      rw [mul_add,←pow_succ'] at lo
      have eq : p*p^(a+1)=(p-1)*p^(a+1)+p^(a+1) := by
        exact calc
          _ = (p-1+1)*p^(a+1) := by rw [Nat.sub_add_cancel hp]
          _ = _ := by rw [add_mul,one_mul]
      omega

theorem heavy_square (hp : p.Prime) (ha : 0<a) :
    tau (p^a) (p^a) ≤ p^a+p^((a-1)/2)+1 := by
  have pp := hp.pos
  by_contra! big
  have cap := tau_spec (m:=p^a) (n:=p^a) (by positivity) (by positivity)
  have pay := toll (m:=p^a) (h:=0) hp ha cap (by omega)
  have lo := scale pp (a-1) a (by omega)
  rw [Nat.sub_add_cancel ha] at lo
  simp only [zero_mul,add_zero] at pay
  omega

theorem toll_test (hp : p.Prime) (ha : 0<a) (h m : ℕ)
    (test : p^a+h*(p^a-p^(a-1))+p^(a-1)<m+extra p a m) :
    tau (p^a) (p^(a+h)) ≤ m := by
  have pp := hp.pos
  by_contra! big
  have cap := tau_spec (m:=p^a) (n:=p^(a+h)) (by positivity) (by positivity)
  have pay := toll hp ha cap big
  omega

theorem square1024 : tau 1024 1024 ≤ 1038 :=
  toll_test (a:=10) Nat.prime_two (by decide) 0 1038 (by decide)

#print axioms heavy_square
#print axioms square1024
end Torus.PrimeBudget
