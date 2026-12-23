import TorusFiveArborRealGeneral
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}


variable {g:κ→Point} {U:Finset κ} {A B:Point}

open Box Box.Cycle Box.Cycle.Pattern

theorem general (hm:0<m) (A:Within m d) (B:Sparse m d) :
    Restores m d ∧ Secure m d ∧ (Partitions m d ↔ m.primeFactors.card≤2):=by
  have K:=restore_all hm A B
  refine ⟨K,K.secure hm,?_,K.partitions hm⟩
  intro L
  by_contra! R
  have F:m≤2^(m.log2+1):=Nat.le_of_lt ((Nat.log2_lt hm.ne').mp (Nat.lt_succ_self _))
  obtain ⟨ι,I,f,E,T,P,_⟩:=counterexample R F
  have J:3≤m.primeFactors.card:=R
  have D:m.primeFactors⊆range (m+1):=fun _ H=>mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_of_dvd hm (Nat.mem_primeFactors.mp H).2.1))
  have C:=card_le_card D
  rw [card_range] at C
  have U:m≠2:=by intro Q;simp [Q,Nat.prime_two.primeFactors] at R
  obtain ⟨V,Y,G⟩:=pentagon P (b:=2*m) (by omega) (by omega)
  exact G (L _ _ _ (Nat.pow_pos hm) T V (by omega))

theorem mixed_powers {q:ℕ} (hp:p.Prime) (hq:q.Prime) (N:p≠q)
    (ha:0<a) (hb:0<b) (D:p^a=2 ∨ d<edge p a) (E:q^b=2 ∨ d<edge q b)
    (L:d<q):Partitions (p^a*q^b) d:=by
  have C:=((Nat.coprime_primes hp hq).mpr N).pow_left a |>.pow_right b
  have M:=Nat.pow_pos hp.pos (n:=a)
  have R:=Nat.pow_pos hq.pos (n:=b)
  have W:Room (q^b) d:=by
    intro l K J
    rwa [(Nat.prime_dvd_prime_iff_eq K hq).mp (K.dvd_of_dvd_pow J)]
  apply (Restores.product M R C W (guaranteed hp ha D) (guaranteed hq hb E)).partitions (Nat.mul_pos M R)
  rw [Nat.primeFactors_mul M.ne' R.ne',Nat.primeFactors_pow _ ha.ne',Nat.primeFactors_pow _ hb.ne',
    hp.primeFactors,hq.primeFactors]
  simpa using card_le_two (a:=p) (b:=q)

theorem mixed729 (hq:Nat.Prime n) (D:52<n):Partitions (729*n) 51:=by
  have X:51<edge n 1:=by rw [edge_one];omega
  simpa only [pow_one, show (3:ℕ)^6=729 by decide] using mixed_powers Nat.prime_three hq (by omega)
    (by decide:0<6) (by decide:0<1) (Or.inr (by decide:51<edge 3 6)) (Or.inr X) (by omega)

theorem mixed225:Partitions 225 3:=
  mixed_powers Nat.prime_three (by decide:Nat.Prime 5) (by decide)
    (by decide:0<2) (by decide:0<2) (Or.inr (by decide)) (Or.inr (by decide)) (by decide)

end Genuine

end Torus.Projection.Energy.Fill
