import TorusFiveArborCopiesMiddle
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
namespace Build
variable {F:Fin 3×Fin p→Point}

theorem grid (P:2<p):tau p (p^2)=2*p:=by
  have K:=power_full_iff (b:=2) (prime p) (by decide:0<1)
  rw [pow_one,formula_odd_prime p (prime p) P,Nat.factorization_pow_self (prime p)] at K
  exact K.mpr le_rfl

theorem binary (b:ℕ) (B:0<b):tau 2 (2^b)=4:=by
  have K:=power_full_iff (b:=b) Nat.prime_two (by decide:0<1)
  rw [formula_binary 1 (by decide),Nat.factorization_pow_self Nat.prime_two] at K
  exact K.mpr B

theorem low (P:2<p) (M:2*p≤2^b):2*p∈possible p (2^b):=by
  have C:=(Nat.coprime_primes (prime p) Nat.prime_two).mpr (show p≠2 by omega)
  have D:=(C.mul_left (C.pow_left 2))
  have L:=tau_spec (prime p).pos (Nat.pow_pos (prime p).pos (n:=2))
  rw [grid P] at L
  obtain ⟨g,G⟩:=L
  let :Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
  have K:=valid_iff (p:=2) (a:=1) (b:=b) (t:=2*p) (by decide) (by omega)
  rw [heightIndex,formula_binary 1 (by decide),Nat.factorization_pow_self Nat.prime_two,
    pow_one,show b+1-(2*1-1)=b by omega] at K
  obtain ⟨F,Q⟩:=K.mpr M
  obtain ⟨f,H,U,_⟩:=tensor (by decide) (by omega) (D.mul_right (D.pow_right b)) G Q
  exact ⟨Fin (2*p)×Fin 2,inferInstance,f,by simp;ring,H,U⟩

theorem high (P:4≤p) (B:0<b):4*p∈possible p (2^b):=by
  have C:=(Nat.coprime_primes Nat.prime_two (prime p)).mpr (show 2≠p by omega)
  have D:=C.mul_left (C.pow_left b)
  have L:=tau_spec (by decide:0<2) (Nat.pow_pos Nat.prime_two.pos (n:=b))
  rw [binary b B] at L
  obtain ⟨g,G⟩:=L
  have K:=valid_iff (p:=p) (a:=1) (b:=2) (t:=4) (by decide) (by decide)
  rw [heightIndex,pow_one,formula_odd_prime p (prime p) (by omega),
    Nat.factorization_pow_self (prime p)] at K
  obtain ⟨F,Q⟩:=K.mpr (by simpa using P)
  obtain ⟨f,H,_,U⟩:=tensor (by omega) (by decide) (D.mul_right (D.pow_right 2)) G Q
  rw [mul_comm 2,mul_comm (2^b)] at H
  exact ⟨Fin 4×Fin p,inferInstance,f,by simp,H,U⟩

#print axioms low
#print axioms high

end Build

end Torus.Projection.Box.Copies.Secant
