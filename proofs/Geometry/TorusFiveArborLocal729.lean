import TorusFiveArborLocalCost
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

/-- For the last input digit this condition involves just p outputs. -/
def FixedClass (p a b:ℕ) (z:ℕ→ℤ) (x:ℕ):Prop:=
  ∀u<p^(a+1),x≡u [MOD p^a] → (p:ℤ)^b ∣ z u-z x

omit [Fact p.Prime] in
theorem lastClass (X:x<p^a):FixedClass p a (a+D) z x ↔ DeepAt p a (a+1) D z x:=by
  constructor
  · intro E u hu B v hv i I A
    rcases I.eq_or_lt with rfl|e
    · have R:=E v hv (B.trans (mod_nat.mp A))
      simpa only [sub_sub_sub_cancel_right] using dvd_sub R (E u hu B)
    have K:=((mod_nat.mp ((pow_dvd_pow _ (show a+1≤ i by omega)).trans A)).eq_of_lt_of_lt hu hv)
    rw [K,sub_self]
    exact dvd_zero _
  intro E u hu B
  have P:0<p:=by
    by_contra! h
    simp [show p=0 by omega] at hu
  exact E x (X.trans_le (Nat.pow_le_pow_right P (Nat.le_succ a))) (Nat.ModEq.refl x)
    u hu a le_rfl (mod_nat.mpr B)

theorem almost729 (H:Feasible 3 6 14 z) (A:0<a) (B:a<6)
    (E:Almost 3 a 6 D z) (S:Short 3 a D z):
    a=5 ∧ D=7 ∧ Feasible 3 5 12 z ∧ Short 3 5 7 z:=by
  have P:Feasible 3 a (a+D) z:=projectAlmost H B.le E S
  have Q:a=5:=by
    by_contra! R
    have U:6=a+(6-a):=by omega
    rw [U] at H E
    exact cannotAlmostThree A (by omega) (by omega) H (by omega) E S
  subst a
  have:=ternaryPrefix (by decide:3≤5) P S
  have L:=Almost.toll (a:=5) (k:=1) (by decide:2<3) (by decide) (by decide) H E
  rw [onePrice (by decide:2<3)] at L
  have R:D=7:=by omega
  subst D
  exact ⟨rfl,rfl,P,S⟩

theorem except729 :
    (∃z,Feasible 3 6 14 z ∧ ∀x<243,∀y<243,x≠y →
      FixedClass 3 5 12 z x ∨ FixedClass 3 5 12 z y) ↔
      ∃z,Feasible 3 5 12 z ∧ ∃s:ZMod 3,∀x<243,load 5 6 s z x=0:=by
  refine Iff.trans ?_ (almostRepeat (a:=5) (d:=6) (by decide:2<3))
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  constructor
  · intro Q x hx y hy xy
    exact (Q _ hx _ hy xy).imp ((lastClass (p:=3) (a:=5) (D:=7) (z:=z) hx).mp) ((lastClass (p:=3) (a:=5) (D:=7) (z:=z) hy).mp)
  intro Q x hx y hy xy
  exact (Q _ hx _ hy xy).imp ((lastClass (p:=3) (a:=5) (D:=7) (z:=z) hx).mpr) ((lastClass (p:=3) (a:=5) (D:=7) (z:=z) hy).mpr)

theorem many729 (H:Feasible 3 6 14 z)
    (Q:¬∃z,Feasible 3 5 12 z ∧ ∃s:ZMod 3,∀x<243,load 5 6 s z x=0):
    ∃x<243,∃y<243,x≠y ∧ ¬FixedClass 3 5 12 z x ∧ ¬FixedClass 3 5 12 z y:=by
  by_contra! T
  apply Q
  apply except729.mp
  exact ⟨z,H,fun x hx y hy xy=>or_iff_not_imp_left.mpr (T _ hx _ hy xy)⟩

#print axioms almost729
#print axioms except729
#print axioms many729

end Divide

end Chain

end Torus
