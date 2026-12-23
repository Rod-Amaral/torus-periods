import TorusFiveArborOrbitRayCutSmall
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem prime_projection (P:p.Prime) (hn:0<n):
    tau p n=tau p (ordProj[p] n):=by
  simpa only [pow_one] using primary P 1 hn

theorem plane_cases (P:p.Prime) (V:2<p) (hn:0<n):
    tau p n=2 ∨ tau p n=p+1 ∨ tau p n=2*p:=by
  rw [prime_projection P hn]
  rcases n.factorization p with _|_|j
  · left
    rw [pow_zero,one_column P.pos]
  · right;left
    rw [pow_one,plane _ P V]
  right;right
  have B:=power_full_iff (b:=j+2) P (by decide:0<1)
  rw [pow_one,formula_odd_prime p P V,Nat.factorization_pow_self P] at B
  exact B.mpr (by omega)

def Sparse (m p:ℕ):Prop:=∀n,0<n → tau m n≤p ∨ tau m n=2*m

theorem sparse_large (L:2*m≤p):Sparse m p:=fun _ _=>Or.inl ((tau_bound ..).trans L)

theorem sparse_prime (Q:q.Prime) (gap:q<p):Sparse q p:=by
  intro n hn
  by_cases L:2<q
  · rcases plane_cases Q L hn with A|A|A
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    exact Or.inr A
  have W:q=2:=by have :=Q.two_le;omega
  subst q
  rw [prime_projection Q hn]
  rcases n.factorization 2 with _|j
  · left
    rw [pow_zero,one_column Q.pos]
    omega
  right
  have B:=power_full_iff (b:=j+1) Q (by decide:0<1)
  rw [formula_binary 1 (by decide),Nat.factorization_pow_self Q] at B
  exact B.mpr (by omega)

theorem two_primes (Q:q.Prime) (P:p.Prime)
    (F:d∈(q^a*p).primeFactors):d=q ∨ d=p:=by
  obtain ⟨D,X,_⟩:=Nat.mem_primeFactors.mp F
  rcases D.dvd_mul.mp X with J|J
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq D Q).mp (D.dvd_of_dvd_pow J))
  exact Or.inr ((Nat.prime_dvd_prime_iff_eq D P).mp J)

end Torus.ArcHeight
