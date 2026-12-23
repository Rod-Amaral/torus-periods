import TorusFiveBandMany
namespace Torus.Duplex.Density
open Finset
variable {a b d m n k p q t j r l X Y C:ℕ}

open Filter

def Test (q p:ℕ) : Prop :=
  if q=3 then 41≤p ∧ Fair.tight p ∧ 3*(p+1)≤2*2^lo p
  else 12*q+4≤p ∧ Ridge.window q p

instance (q p:ℕ) : Decidable (Test q p) := by
  unfold Test Ridge.window Ridge.Short
  split <;> infer_instance

def covered (q X:ℕ) := X.primesLE.filter (Test q)
def value (q p:ℕ) := if q=3 then baseHeight p*6*p^2 else Ridge.answer q p

theorem solved (hq:q.Prime) (size:q=3 ∨ 89≤q) (h:p∈covered q X) :
    IsLeast {M | SetPeriod (2*q*p) M} (value q p) ∧
      ∀M, SetPeriod (2*q*p) M → value q p∣M := by
  obtain ⟨hp,g⟩ := mem_filter.mp h
  obtain ⟨_,prime⟩ := Nat.mem_primesLE.mp hp
  rcases size with rfl|b
  · rw [Test,ite_eq_left rfl] at g
    exact Fair.least prime g.1 g.2.1 g.2.2
  rw [Test,ite_eq_right (by omega:q≠3)] at g
  rw [value,ite_eq_right (by omega:q≠3)]
  exact Ridge.least prime hq b g.1 g.2

theorem large_primes (big:89≤q) :
    ∀ᶠ X:ℕ in atTop,X.primeCounting≤64*q*(covered q X).card := by
  obtain ⟨N,pos,H⟩ := many
  filter_upwards [eventually_ge_atTop (q^N)] with X hx
  let b := Nat.log q X
  have up : q^b≤X := Nat.pow_log_le_self _ (by have : 0<q^N := (by positivity);omega)
  have last : X≤q*q^b := by
    rw [←pow_succ']
    exact (Nat.lt_pow_succ_log_self (by omega:1<q) _).le
  have B : N≤b := Nat.le_log_of_pow_le (by omega:1<q) hx
  have base : N≤q^b := B.trans (Nat.lt_pow_self (by omega:1<q)).le
  obtain ⟨d,e⟩ := Ridge.starts q b
  have bound := H X (q^b) (Ridge.start q b) 2 q (covered q X) base up last
    (by omega) (by decide) (by omega) (by
      intro p hp l u
      have g := in_window big (pos.trans B) l u
      have z := Nat.mul_le_mul_right (q^b) (by omega:Ridge.start q b+2≤100)
      refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩,?_⟩
      rw [Test,ite_eq_right (by omega:q≠3)]
      exact g)
  rw [mul_assoc 128] at bound
  rw [mul_assoc 64]
  omega

theorem three_primes :
    ∀ᶠ X:ℕ in atTop,X.primeCounting≤31104*(covered 3 X).card := by
  obtain ⟨N,pos,H⟩ := many
  filter_upwards [eventually_ge_atTop (3^(N+8))] with X hx
  let d := Nat.log 3 X
  have B : N+8≤d := Nat.le_log_of_pow_le (by decide:1<3) hx
  obtain ⟨j,l,a,g⟩ := cover (d-4)
  let b := d-4+j
  have high : b≤d := by unfold b;omega
  have low : d+1≤b+5 := by unfold b;omega
  have large : N+4≤b := by unfold b;omega
  have upper : 3^b≤X := (Nat.pow_le_pow_right (by decide:0<3) high).trans
    (Nat.pow_log_le_self _ (by have : 0<3^(N+8) := (by positivity);omega))
  have top : X≤243*3^b := by
    rw [show 243=3^5 by decide,mul_comm,←pow_add]
    exact (Nat.lt_pow_succ_log_self (by decide:1<3) _).le.trans
      (Nat.pow_le_pow_right (by decide) low)
  have pos' : 81≤3^b := Nat.pow_le_pow_right (by decide:0<3) (by omega:4≤b)
  have base : N≤3^b := (show N≤b by omega).trans (Nat.lt_pow_self (by decide:1<3)).le
  have no : ¬ (3^b).Prime := by
    have l : 3 ∣ 3^b := dvd_pow_self 3 (by omega:b≠0)
    intro prime
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp l
    omega
  have bound := H X (3^b) 99 1 243 (covered 3 X) base upper top
    (by decide) (by decide) (by decide) (by
      intro p hp e f
      have neq : p≠3^b := fun z => no (z ▸ hp)
      have good := in_three (b:=b) (by omega) g e (by omega)
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩,by
        rw [Test,ite_eq_left rfl];exact ⟨by omega,good⟩⟩)
  rwa [one_mul] at bound

#print axioms solved
#print axioms large_primes
#print axioms three_primes
end Torus.Duplex.Density
