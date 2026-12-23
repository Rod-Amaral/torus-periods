import TorusFiveArborCopiesUpper
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

def possible (p n:ℕ):Set ℕ:=
  {k|∃(ι:Type) (I:Fintype ι) (f:ι→Point),@Fintype.card ι I=4*p ∧
    Cap (p*2) (p^2*n) f ∧ (support p (p^2) f).card=k}

theorem exact_at (P:2<p) (T:Triangles p) (L:p<2^b) (B:2^b≤p+3) (D:2^b<2*p):
    IsLeast (possible p (2^b)) (3*p):=by
  have C:=(Nat.coprime_primes Nat.prime_two (prime p)).mpr (show 2≠p by omega)
  have U:=C.mul_left (C.pow_left b)
  have N:0<(2:ℕ)^b:=by omega
  constructor
  · obtain ⟨f,H,K⟩:=Build.upper P L
    exact ⟨Build.Id p,inferInstance,f,Build.size _,H,
      le_antisymm K (sharpen P T N B D U H (Build.size _))⟩
  rintro k ⟨ι,I,f,E,H,rfl⟩
  exact sharpen P T N B D U H E

theorem sharp58:exactFormula 58=29^2*32 ∧ IsLeast (possible 29 32) 87:=by
  let :Fact (Nat.Prime 29):=⟨by decide⟩
  exact ⟨formula58,exact_at (b:=5) (by decide) triangles29 (by decide) (by decide) (by decide)⟩

#print axioms sharp58

end Torus.Projection.Box.Copies.Secant
