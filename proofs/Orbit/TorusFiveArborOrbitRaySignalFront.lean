import TorusFiveArborOrbitRaySignalRises
namespace Torus.Indicator
open Finset
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem supported_mul (S:Supported m n) (F:q∈m.primeFactors):Supported m (n*q):=by
  obtain ⟨Q,V,_⟩:=Nat.mem_primeFactors.mp F
  intro p P X
  rcases P.dvd_mul.mp X with D|D
  · exact S _ P D
  rwa [(Nat.prime_dvd_prime_iff_eq P Q).mp D]

theorem boundary_exists (hm:1<m) (H:IsPeriod m u) (S:Supported m u)
    (E:n∈exceptions m u):
    ∃d:ℕ,n∣d ∧ d∈exceptions m u ∧ Boundary m d:=by
  let f:=(exceptions m u).filter fun d=>n∣d
  have B:f.Nonempty:=⟨n,mem_filter.mpr ⟨E,dvd_refl _⟩⟩
  obtain ⟨d,X,J⟩:=exists_max_image f id B
  obtain ⟨Y,D⟩:=mem_filter.mp X
  obtain ⟨V,Z,G⟩:=(canonical hm H S).mp Y
  refine ⟨d,D,Y,G,fun q Q=>?_⟩
  by_contra W
  have L:=(Nat.mem_primeFactors.mp Q).1
  have R:=(canonical hm H S).mpr ⟨Nat.mul_pos V L.pos,supported_mul Z Q,W⟩
  have U:d*q≤d:=J (d*q) (mem_filter.mpr ⟨R,D.trans (dvd_mul_right ..)⟩)
  have :=Nat.mul_lt_mul_of_pos_left L.one_lt V
  rw [mul_one] at this
  exact this.not_ge U

noncomputable def rising (m u:ℕ):Finset ℕ:=by
  classical
  exact (u/rad m).divisors.filter fun n=>Rises m n

theorem mem_rising (hm:1<m) (H:IsPeriod m u) (S:Supported m u):
    n∈rising m u ↔ n∈exceptions m u ∧ Rises m n:=by
  classical
  rw [←reduced_eq hm H S]
  simp only [rising,mem_filter,Nat.mem_divisors,mem_exceptions]
  constructor
  · rintro ⟨⟨D,V⟩,Y⟩
    exact ⟨⟨D,V,Y.strict (Nat.pos_of_dvd_of_pos D (Nat.pos_of_ne_zero V))⟩,Y⟩
  rintro ⟨⟨D,V,_⟩,Y⟩
  exact ⟨⟨D,V⟩,Y⟩

theorem rising_formula (hm:1<m) (H:IsPeriod m u) (S:Supported m u):
    exactFormula m=rad m*(rising m u).lcm id:=by
  rw [loss_formula hm H S]
  congr 1
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd_iff.mpr
    intro n E
    obtain ⟨d,D,Y,B⟩:=boundary_exists hm H S E
    have V:=((canonical hm H S).mp Y).1
    exact D.trans (dvd_lcm (f:=id) ((mem_rising hm H S).mpr ⟨Y,B.rises V⟩))
  exact Finset.lcm_dvd_iff.mpr (fun _ F=>dvd_lcm (f:=id) ((mem_rising hm H S).mp F).1)

end Torus.Indicator
