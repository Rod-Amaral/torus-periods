import TorusFiveArborPairLast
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

/-- The test for one representative uses only the original values z y
of the other groups, even if they will choose different representatives. -/
def Allowed (p a m D:ℕ) (z:ℕ→ℤ) (x u:ℕ):Prop:=
  ∀y<p^a,x≠y → Shallower p a m z x y → ∃d≤D,DeepAt p a m d z y ∧
    ∀j<a,Exact p j ((y:ℤ)-x) → ¬(p:ℤ)^(j+d) ∣ z y-z u

def Choices (p a m D:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<p^a,∃u<p^m,x≡u [MOD p^a] ∧ Allowed p a m D z x u

structure Chosen (p a m D:ℕ) (z w:ℕ→ℤ):Prop where
  lip:Lip p w
  get:∀x<p^a,∃u<p^m,x≡u [MOD p^a] ∧ Allowed p a m D z x u ∧ w x=z u

theorem PairCut.choices (E:PairCut p a m D z) (am:a≤m):Choices p a m D z:=by
  intro x hx
  refine ⟨x,hx.trans_le (Nat.pow_le_pow_right (prime p).pos am),Nat.ModEq.refl x,?_⟩
  intro y hy xy R
  obtain ⟨d,I,S,T⟩:=E.movable hx hy xy R
  exact ⟨d,I,T,S⟩

theorem Choices.pick (E:Choices p a m D z) (L:Lip p z):∃w,Chosen p a m D z w:=by
  have K (x:ℕ):∃u<p^m,x%p^a≡u [MOD p^a] ∧ Allowed p a m D z (x%p^a) u:=
    E _ (Nat.mod_lt x (Nat.pow_pos (prime p).pos))
  choose f F using K
  let g:=fun x=>f (x%p^a)
  have congr (x:ℕ):x≡g x [MOD p^a]:=by
    have B:=(F (x%p^a)).2.1
    unfold g
    simp only [Nat.ModEq,Nat.mod_mod] at B ⊢
    exact B
  refine ⟨fun x=>z (g x),?_,?_⟩
  · intro j x y A
    by_cases J:a≤j
    · have R:x%p^a=y%p^a:=mod_nat.mp ((pow_dvd_pow _ J).trans A)
      simp [g,R]
    apply L
    have R (u:ℕ):(g u:ℤ)≡u [ZMOD (p:ℤ)^j]:=by
      apply Int.ModEq.of_dvd (pow_dvd_pow _ (show j≤a by omega))
      rw [←Int.natCast_pow,Int.natCast_modEq_iff]
      exact (congr u).symm
    exact ((R y).sub (R x)).dvd_iff.mpr A
  intro x hx
  have B:=F x
  simp only [Nat.mod_eq_of_lt hx] at B ⊢
  exact ⟨_,B.1,B.2.1,B.2.2,by simp [g,Nat.mod_eq_of_lt hx]⟩

#print axioms Choices.pick

end Divide

end Chain

end Torus
