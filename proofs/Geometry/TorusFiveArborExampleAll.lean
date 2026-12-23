import TorusFiveArborExampleChoose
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
theorem twins_close (odd:2<p) (δ:ℤ):
    (p:ℤ)^4∣graph p δ (p-1)-graph p δ 1:=by
  have K:sq p 1=sq p (p-1):=by
    change ((↑(1:ℕ):ℤ)^2)≡(↑(p-1:ℕ):ℤ)^2 [ZMOD p]
    rw [Int.modEq_iff_dvd,Int.natCast_sub (by omega:1≤p),Int.natCast_one]
    exact ⟨(p:ℤ)-2,by ring⟩
  have X:pos p 1=2:=by
    rw [pos,Nat.mod_eq_of_lt (by omega:1<p),ite_eq_left (by omega)]
  have Y:pos p (p-1)=4:=by
    rw [pos,Nat.mod_eq_of_lt (by omega:p-1<p),ite_eq_right (by omega)]
  simp [graph,K,X,Y,Nat.div_eq_of_lt (by omega:1<p),Nat.div_eq_of_lt (by omega:p-1<p),
    show sq p 0=0 by simp [sq]]

theorem rawFails (odd:2<p) (δ:ℤ):¬Separated p 1 2 (graph p δ):=by
  intro E
  obtain ⟨d,S,T⟩:=E 1 (by rw [pow_one];omega) (p-1) (by rw [pow_one];omega) (by omega)
  have bd (x:ℕ) (X:x<p) (K:DeepAt p 1 2 d (graph p δ) x):d<4:=by
    by_contra! L
    exact varied X (K.lower (by have:=pos_cases p x;omega))
  have L:d<4:=T.elim (bd _ (by omega)) (bd _ (by omega))
  have A:Exact p 0 ((↑(p-1:ℕ):ℤ)-↑(1:ℕ)):=by
    refine ⟨by simp,?_⟩
    rw [zero_add,pow_one,←Int.modEq_iff_dvd,Int.natCast_modEq_iff]
    exact fun V=>absurd (V.eq_of_lt_of_lt (by omega) (by omega)) (by omega)
  exact S _ (by decide:0<1) A ((pow_dvd_pow _ (by omega:0+d≤4)).trans (twins_close odd δ))

theorem allExceptions (p:ℕ) [Fact p.Prime] (odd:2<p):
    ∃z,Feasible p 2 7 z ∧ (∀x<p,¬FixedClass p 1 5 z x) ∧
      (∀D,Almost p 1 2 D z → ¬Short p 1 D z) ∧
      ¬Separated p 1 2 z ∧ Choices p 1 2 3 z:=by
  obtain ⟨δ,M⟩:=existsMiss odd
  exact ⟨_,feasible M,fun _ X=>allEarly _ X,
    fun _ W S=>rawFails odd δ (W.pairCut S).separated,rawFails odd δ,choices p δ⟩

#print axioms rawFails
#print axioms allExceptions

end Examples

end Divide

end Chain

end Torus
