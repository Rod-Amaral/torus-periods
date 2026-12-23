import TorusFiveArborDivideExample
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

namespace Divide
open Torus.Pencil.Arbor.Depth
variable {U V R T X Y:ℤ} {D h c t:ℕ}

/-- Only one input class is required to gain D digits internally. -/
def DeepAt (p a m D:ℕ) (z:ℕ→ℤ) (u:ℕ):Prop:=
  ∀x<p^m,u≡x [MOD p^a] → ∀y<p^m,∀i,a≤ i → (p:ℤ)^i∣(y:ℤ)-x → (p:ℤ)^(i+D)∣z y-z x

omit [Fact p.Prime] in
theorem DeepAt.extend (E:DeepAt p a m D z x):
    ∃w,Deep p a m D w ∧ ∀y,x≡y [MOD p^a] → w y=z y:=by
  refine ⟨fun y=>if x≡y [MOD p^a] then z y else 0,?_,fun y Y=>ite_eq_left Y⟩
  intro u hu v hv i I A
  have B:u≡v [MOD p^a]:=mod_nat.mp ((pow_dvd_pow _ I).trans A)
  by_cases C:x≡u [MOD p^a]
  · simp only [ite_eq_left C,ite_eq_left (C.trans B)]
    exact E _ hu C _ hv i I A
  have V:¬x≡v [MOD p^a]:=fun W=>C (W.trans B.symm)
  simp [C,V]

theorem DeepAt.finish (E:DeepAt p a m D z y) (L:Adjustable p a D U V) (am:a≤m)
    (hy:y<p^a) (A:(y:ℤ)-x≡R*U [ZMOD (p:ℤ)^a])
    (B:(p:ℤ)*z y-p*z x≡R*V [ZMOD (p:ℤ)^(a+D)]) (n:ℕ):
    ∃l<p^m,∃s:ℤ,y≡l [MOD p^a] ∧ (l:ℤ)-x≡s*U [ZMOD (p:ℤ)^m] ∧
      (p:ℤ)*z l-p*z x≡s*V [ZMOD (p:ℤ)^n]:=by
  obtain ⟨w,W,Q⟩:=E.extend
  rw [←Q y (Nat.ModEq.refl y)] at B
  obtain ⟨l,hl,s,J,H,K⟩:=iterate (X:=x) (Y:=p*z x) (R:=R) W L am hy
    (by simpa using A.add_left x) (by simpa using B.add_left (p*z x)) (m+n)
  rw [min_eq_right (by omega:m≤a+(m+n))] at H
  rw [←Int.natCast_pow,Int.natCast_modEq_iff] at J
  rw [Q l J] at K
  refine ⟨l,hl,s,J,?_,?_⟩
  · simpa only [add_sub_cancel_left] using H.sub_right x
  simpa only [add_sub_cancel_left] using (K.of_dvd
    (pow_dvd_pow _ (show n≤a+(m+n)+D by omega))).sub_right (p*z x)

#print axioms DeepAt.finish

end Divide

end Chain

end Torus
