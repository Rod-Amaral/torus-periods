import TorusFiveBinaryTiles
import TorusFiveSixFinal

namespace Torus.BinaryLift
open BinaryCases.Six

def sample : Fin 12 → Point :=
  GridCert.pt #[(0,0),(0,1),(4,120),(4,121),(2,102),(2,103),
    (3,114),(3,115),(1,60),(1,61),(5,36),(5,37)]

def label (i : Fin 12) := ((sample i).2%16).toNat

theorem encoded : Keys sample 2 label := by
  constructor
  · decide +kernel
  · decide +kernel
  · unfold Function.Injective
    decide +kernel
  · decide +kernel

set_option maxHeartbeats 6000000 in
theorem sound : Cap 6 36 sample := by
  have check : ∀ i j k, i≠j → i≠k → j≠k →
      GridCert.clears 6 36 (sample i) (sample j) (sample k) = true := by decide +kernel
  intro i j k ij ik jk L
  obtain ⟨l,m,x,y,lx,ly,mx,my⟩ := L
  exact GridCert.excludes (check i j k ij ik jk)
    ⟨l*x,l*y,m*x,m*y,lx.symm,ly.symm,mx.symm,my.symm,by ring⟩

theorem fill (a : ℕ) :
    HasCap (3*2^(a+1)) (9*2^(2*(a+1))) (2*(3*2^(a+1))) := by
  have c := lift (r:=3) (s:=9) (by decide) sound encoded a
  rw [show 2+2*a=2*(a+1) by omega,show 12*2^a=2*(3*2^(a+1)) by ring] at c
  exact c

theorem full (a : ℕ) (ha : 0<a) : tau (3*2^a) (9*2^(2*a)) = 2*(3*2^a) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  exact le_antisymm (tau_bound _ _) (le_tau (by positivity) (fill j))

theorem double (a : ℕ) (ha : 0<a) : Amplifies 3 2 a (2*a) := by
  have prod (s : ℕ) (pos : 0<s) (co : Nat.Coprime (3*s) 2) (sm : tau 3 s ≤ 4) :
      tau (3*2^a) (s*2^(2*a)) = 2^a*tau 3 s := by
    have e : tau (2^a) (2^(2*a-1))=2*2^a := by
      apply (power_full_iff Nat.prime_two ha).mpr
      rw [formula_binary a ha,Nat.factorization_pow_self Nat.prime_two]
    have w := Transfer.product 3 s a (2*a-1) 1 ha (by decide) pos co sm e
    rwa [show 2*a-1+1=2*a by omega] at w
  intro s hs
  rw [period3] at hs
  have div : s ∣ 3^2 := (Nat.mem_divisors.mp hs).1
  obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp div
  subst s
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact prod 1 (by decide) (by decide) (by rw [one_column (by decide : 0<3)];decide)
  · exact prod 3 (by decide) (by decide) (by rw [plane 3 (by decide) (by decide)])
  change tau (3*2^a) (9*2^(2*a))=2^a*tau 3 9
  rw [full a ha,base3]
  ring

theorem range (a : ℕ) (ha : 0<a) :
    (exactFormula (3*2^a)).factorization 2 = 2*a-1 ∨
    (exactFormula (3*2^a)).factorization 2 = 2*a := by
  have hm : 1 < 3*2^a := by have := Nat.two_pow_pos a;omega
  obtain ⟨per,least⟩ := formula_period _ hm
  have up := (amplification_iff Nat.prime_two (by decide : 0<3) ha
    (by decide) hm per.1 least).mp (double a ha)
  have dn := full_component hm per.1 (show 2 ∈ (3*2^a).primeFactors from
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_right (dvd_pow_self _ ha.ne') _, by omega⟩)
  have ne : (3:ℕ)≠0 := by decide
  have fac : (3*2^a).factorization 2 = a := by
    rw [Nat.factorization_mul ne (by positivity),add_apply,Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣3),zero_add]
  rw [fac] at dn
  have lo := (power_full_iff Nat.prime_two ha).mp dn
  rw [formula_binary a ha,Nat.factorization_pow_self Nat.prime_two] at lo
  omega

#print axioms fill
#print axioms double
#print axioms range
end Torus.BinaryLift
