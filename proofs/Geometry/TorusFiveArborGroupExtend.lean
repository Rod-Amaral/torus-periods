import TorusFiveArborGroupProject
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

def extend (r s p a D k:ℕ) (g:ι→Point) (z:ℕ→ℤ) (i:ι) (x:Fin (p^k)):Point:=
  ((g i).1+r*(p:ℤ)^a*x.val,(g i).2+s*(p:ℤ)^(a+D)*(p*z x.val))

variable {x y t:Fin (p^k)}

omit [Fact p.Prime] in
theorem retained (i:ι) (x:Fin (p^k)):
    (extend r s p a D k g z i x).1≡(g i).1 [ZMOD r] ∧
    (extend r s p a D k g z i x).2≡(g i).2 [ZMOD s]:=by
  simp [extend,mul_assoc]

omit [Fact p.Prime] in
theorem projected (i:ι) (x:Fin (p^k)):
    (extend r s p a D k g z i x).1≡(g i).1 [ZMOD (p:ℤ)^a] ∧
    (extend r s p a D k g z i x).2≡(g i).2 [ZMOD (p:ℤ)^(a+D)]:=by
  exact ⟨low_dvd (dvd_mul_left _ _),
    low_dvd (dvd_mul_left _ _)⟩

omit [Fact p.Prime] in
theorem inherited :Constant r s (extend r s p a D k g z):=by
  intro i x y
  have B (t:Fin (p^k)):=retained (r:=r) (s:=s) (a:=a) (D:=D) (g:=g) (z:=z) i t
  exact ⟨(B x).1.trans (B y).1.symm,(B x).2.trans (B y).2.symm⟩

omit [Fact p.Prime] in
theorem extend_gap (S:Separated p a D g) (ij:i≠j):
    Gap p a D (extend r s p a D k g z i x) (extend r s p a D k g z j y):=by
  have B (i:ι) (t:Fin (p^k)):=projected (r:=r) (s:=s) (a:=a) (D:=D) (g:=g) (z:=z) i t
  exact ((S j i ij.symm).change (B i x).1.symm (B i x).2.symm).symm.change
    (B j y).1.symm (B j y).2.symm

theorem extendedGroup (co:r.Coprime p) (L:Lip p z) (i:ι):
    Group p a (a+k) D (extend r s p a D k g z i):=by
  have R:¬(p:ℤ)∣r:=by
    rw [Int.natCast_dvd_natCast]
    exact (prime p).coprime_iff_not_dvd.mp co.symm
  have B (x:Fin (p^k)):=(projected (r:=r) (s:=s) (a:=a) (D:=D) (g:=g) (z:=z) i x).1
  constructor
  · intro x y
    exact (B x).trans (B y).symm
  · intro x X T
    obtain ⟨b,K⟩:=Int.modEq_iff_dvd.mp ((B x).symm.trans T)
    obtain ⟨u,U⟩:=Pencil.inverse R k
    obtain ⟨v,hv,V⟩:=residue p k (u*b)
    refine ⟨⟨v,hv⟩,?_⟩
    have Q:(r:ℤ)*v≡b [ZMOD (p:ℤ)^k]:=by
      apply (V.mul_left (r:ℤ)).trans
      simpa [mul_assoc] using U.mul_right b
    change (g i).1+r*(p:ℤ)^a*v≡X [ZMOD (p:ℤ)^(a+k)]
    rw [pow_add,mul_comm (r:ℤ),mul_assoc]
    convert Q.mul_left'.add_left (g i).1 using 1
    omega
  intro x y t I _ A
  obtain ⟨e,rfl⟩:=Nat.exists_eq_add_of_le I
  simp only [Int.modEq_iff_dvd,extend,add_sub_add_left_eq_sub,←mul_sub] at A ⊢
  rw [pow_add,mul_comm (r:ℤ),mul_assoc,Int.mul_dvd_mul_iff_left
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))] at A
  have K:=L ((Nat.prime_iff_prime_int.mp (prime p)).pow_dvd_of_dvd_mul_left _ R A)
  rw [show a+e+D+1=a+D+(1+e) by omega,pow_add _ (a+D),pow_add _ 1,pow_one,mul_assoc (s:ℤ)]
  exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ (mul_dvd_mul_left _ K)) _

#print axioms extendedGroup

end Torus.Compression
