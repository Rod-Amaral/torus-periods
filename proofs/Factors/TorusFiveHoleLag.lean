import TorusFiveHoleCost
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}
variable {L t:ℕ}

def Lag (p:ℕ) [Fact p.Prime] (z:ℕ→ℤ) : ℕ → Prop
 | 0 => True
 | t+1 => ¬Active (root p z) ∧ ∀ i:ZMod p, Lag p (child z i) t

theorem Lag.deep (g:Lag p z t) (hz:Lip p z) (lt:d<t)
    (dx':(p:ℤ)^d ∣ (y:ℤ)-x) : (p:ℤ)^(d+1) ∣ z y-z x := by
  induction t generalizing z x y d with
  | zero => omega
  | succ t ih =>
    rw [Lag] at g
    cases d with
    | zero =>
      have s (w:ℕ) : (z w:F)=root p z (w:F) := by
        simpa only [put_self] using residue hz (w:F) (w/p)
      rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,s,s]
      exact Classical.byContradiction (fun u => g.1 ⟨_,_,u⟩)
    | succ d =>
      have de : (x:F)=(y:F) := by
        rw [←Int.cast_natCast x,←Int.cast_natCast y,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
        exact (dvd_pow_self _ (Nat.succ_ne_zero d)).trans dx'
      have e : put (x:F) (y/p)=y := by rw [de,put_self]
      have h : (p:ℤ)^d ∣ (↑(y/p):ℤ)-↑(x/p) := by
        rw [←mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero),
          ←pow_succ',←dx (x:F),put_self,e]
        exact dx'
      have m := mul_dvd_mul_left (p:ℤ) (ih (g.2 (x:F)) (hz.sub _) (by omega) h)
      rw [←pow_succ',←dy hz,put_self,e] at m
      exact m

theorem Lag.stop (g:Lag p z t) (hz:Lip p z) (le:a≤t) : Quiet p a z := by
  induction a generalizing t z with
  | zero => exact zero_quiet p z
  | succ a ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [Lag] at g
      exact all_quiet hz g.1 (fun i => ih (g.2 i) (hz.sub _) (by omega))

theorem Quiet.lag (q:Quiet p a z) (hz:Lip p z) (le:t≤a) : Lag p z t := by
  induction t generalizing a z with
  | zero => trivial
  | succ t ih =>
    cases a with
    | zero => omega
    | succ a =>
      have b : Prefix p (a+1) 1 z := fun _ hx _ hy => Quiet.deep hz q hx hy (k:=0) (by simp)
      rw [Lag]
      refine ⟨b.flat,fun i => ih (a:=a) ?_ (hz.sub _) (by omega)⟩
      intro x hx r hr
      have m := q _ (put_lt i hx) r hr
      rw [unit_step hz] at m
      exact (mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left m)).resolve_left (prime p).ne_zero

#print axioms Lag.deep
#print axioms Lag.stop
end Torus.Pencil
