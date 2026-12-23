import TorusFiveArborExampleGraph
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

namespace Examples
variable {δ:ℤ}

omit [Fact p.Prime] in
theorem reverseOrder (E:Exact p d (X-Y)):Exact p d (Y-X):=by
  rw [←neg_sub]
  exact ⟨dvd_neg.mpr E.1,mt dvd_neg.mp E.2⟩

omit [Fact p.Prime] in
theorem different (N:sq p x≠sq p y):Exact p 0 (graph p δ y-graph p δ x):=by
  refine ⟨by simp,?_⟩
  rw [zero_add,pow_one]
  exact fun Q=>N (sq_iff.mp (((graph_base p y δ).sub (graph_base p x δ)).dvd_iff.mp Q))

theorem twins_order (M:Miss p δ) (B:sq p x=sq p y) (X:pos p x=2) (Y:pos p y=4):
    Exact p 2 (graph p δ y-graph p δ x) ∨ Exact p 4 (graph p δ y-graph p δ x):=by
  simp only [graph,X,Y,ite_true,show ¬4=2 by decide,ite_false,B,sub_zero,
    add_sub_add_left_eq_sub]
  by_cases W:sq p (x/p)=0
  · right
    rw [W,mul_zero,sub_zero]
    exact (Orders.exact_scale (k:=4) (J:=0) _).mpr ⟨by simp,by simpa using M (y/p)⟩
  left
  rw [show (p:ℤ)^4=(p:ℤ)^2*(p:ℤ)^2 by ring,mul_assoc,←mul_sub]
  apply (Orders.exact_scale (k:=2) (J:=0) _).mpr
  refine ⟨by simp,?_⟩
  rw [zero_add,pow_one]
  intro Q
  have P:(p:ℤ) ∣ sq p (x/p):=by
    simpa only [sub_sub_cancel] using dvd_sub
      (dvd_mul_of_dvd_left (dvd_pow_self (p:ℤ) (by decide:2≠0)) (sq p (y/p)-δ)) Q
  have K:=sq_iff (p:=p) (y:=x/p) (x:=0)
  rw [show sq p 0=0 by simp [sq],sub_zero] at K
  exact W (K.mp P).symm

theorem outside (M:Miss p δ) (N:x%p≠y%p):
    ∃d,(d=0 ∨ d=2 ∨ d=4) ∧ Exact p d (graph p δ y-graph p δ x):=by
  by_cases B:sq p x=sq p y
  · rcases flip N B with ⟨X,Y⟩|⟨X,Y⟩
    · rcases twins_order M B X Y with T|T
      · exact ⟨2,by simp,T⟩
      exact ⟨4,by simp,T⟩
    rcases twins_order M B.symm Y X with T|T
    · exact ⟨2,by simp,reverseOrder T⟩
    exact ⟨4,by simp,reverseOrder T⟩
  exact ⟨0,by simp,different B⟩

omit [Fact p.Prime] in
theorem inside_order (B:x%p=y%p) (E:Exact p d (graph p δ y-graph p δ x)):d=2 ∨ d=4:=by
  rw [inside B] at E
  have U:sq p (x/p)≠sq p (y/p):=by
    intro N
    exact E.2 (by rw [N,sub_self,mul_zero];exact dvd_zero _)
  have R:Exact p (pos p x) ((p:ℤ)^(pos p x)*(sq p (y/p)-sq p (x/p))):=by
    constructor
    · exact dvd_mul_right _ _
    intro T
    rw [pow_succ] at T
    have H:0<p:=by
      by_contra! h
      exact U (by simp [show p=0 by omega])
    exact U (sq_iff.mp (Int.dvd_of_mul_dvd_mul_left
      (pow_ne_zero _ (Int.natCast_ne_zero.mpr H.ne')) T))
  rw [exact_unique E R]
  exact pos_cases p x

#print axioms outside
#print axioms inside_order

end Examples

end Divide

end Chain

end Torus
