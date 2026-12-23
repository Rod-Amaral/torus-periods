import TorusFiveArborDoubleEven
namespace Torus.Projection.Box.Cycle
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

open Pencil Pattern Pattern.Anchor
variable {r s h:ℕ}

theorem even_min [Fintype ι] (N:0<m) (A:0<n) (P:2∣m)
    (D:n.factorization 2=2*m.factorization 2-1)
    (H:Cap m n f) (J:Fintype.card ι=2*m):
    Sheet m f (univ.filter (fun i=>Box.label f 2 i=0)) ∧
      Sheet m f (univ \ univ.filter (fun i=>Box.label f 2 i=0)):=by
  apply binary N A P _ H J
  rw [heightIndex,formula_binary _ (Nat.prime_two.factorization_pos_of_dvd N.ne' P),
    Nat.factorization_pow_self Nat.prime_two,D]

theorem fixed_three (R:1<r) (S:1<s) (C:Nat.Coprime 3 (r*s)) (D:r.Coprime s)
    (L:3*r*s≤2^h):
    0<high r s h ∧ OtherMin (3*r*s) (high r s h) 3 ∧
    ∃f:Item (dims r s)→Point,Fintype.card (Item (dims r s))=2*(3*r*s) ∧
      Cap (3*r*s) (high r s h) f ∧ ¬∃W:Finset (Item (dims r s)),Sheet (3*r*s) f W:=by
  obtain ⟨H,V,f,J,G,_,Q⟩:=two_more R S C D L
  have E:0<3*r*s:=by positivity
  refine ⟨H,?_,f,J,G,fun ⟨W,Y⟩=>Q ⟨W,(all_choices E).mpr Y⟩⟩
  intro p P
  rw [Nat.prime_three.primeFactors,mem_singleton] at P
  subst p
  refine ⟨Nat.prime_three.mem_primeFactors (by rw [mul_assoc];exact dvd_mul_right _ _) E.ne',?_⟩
  have U:(3*r*s).factorization 3=1:=by
    rw [mul_assoc,Nat.factorization_mul (by decide) (by positivity),add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.prime_three.coprime_iff_not_dvd.mp C),add_zero]
    exact Nat.Prime.factorization_self Nat.prime_three
  rw [V,U,heightIndex,pow_one,formula_odd_prime 3 Nat.prime_three (by decide),
    Nat.factorization_pow_self Nat.prime_three]

#print axioms even_min
#print axioms fixed_three

end Torus.Projection.Box.Cycle
