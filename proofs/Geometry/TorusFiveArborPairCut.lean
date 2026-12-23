import TorusFiveArborLocal729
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

omit [Fact p.Prime] in
theorem DeepAt.lower (E:DeepAt p a m D z x) (le:d≤D):DeepAt p a m d z x:=by
  intro u hu X v hv i I A
  exact (pow_dvd_pow _ (Nat.add_le_add_left le i)).trans (E _ hu X _ hv _ I A)

omit [Fact p.Prime] in
theorem Fast.higher (E:Fast p a d z x y) (le:d≤D):Fast p a D z x y:=by
  intro j J A K
  exact E _ J A ((pow_dvd_pow _ (Nat.add_le_add_left le j)).trans K)

/-- Every distinct pair of representatives separates at its own threshold.
Only one of its two classes needs to gain that many digits internally. -/
def PairCut (p a m D:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<p^a,∀y<p^a,x≠y → ∃d≤D,Fast p a d z x y ∧
    (DeepAt p a m d z x ∨ DeepAt p a m d z y)

omit [Fact p.Prime] in
theorem Almost.pairCut (E:Almost p a m D z) (S:Short p a D z):PairCut p a m D z:=
  fun _ hx _ hy xy=>⟨D,le_rfl,S _ hx _ hy,E _ hx _ hy xy⟩

omit [Fact p.Prime] in
theorem PairCut.short (E:PairCut p a m D z):Short p a D z:=by
  intro x hx y hy j J A
  have K:x≠y:=by
    rintro rfl
    exact A.2 (by rw [sub_self];exact dvd_zero _)
  obtain ⟨d,L,F,_⟩:=E _ hx _ hy K
  exact F.higher L _ J A

/-- Order representatives by the gains guaranteed inside their classes. -/
def Shallower (p a m:ℕ) (z:ℕ→ℤ) (x y:ℕ):Prop:=
  ∀d,DeepAt p a m d z x → DeepAt p a m d z y

omit [Fact p.Prime] in
theorem Shallower.total (p a m:ℕ) (z:ℕ→ℤ) (x y:ℕ):
    Shallower p a m z x y ∨ Shallower p a m z y x:=by
  by_cases X:Shallower p a m z x y
  · exact .inl X
  unfold Shallower at X
  push Not at X
  obtain ⟨d,K,N⟩:=X
  right
  intro e E
  exact K.lower (le_of_not_gt (fun L=>N (E.lower L.le)))

omit [Fact p.Prime] in
theorem Shallower.trans (X:Shallower p a m z x y) (Y:Shallower p a m z y l):
    Shallower p a m z x l:=fun d T=>Y d (X d T)

omit [Fact p.Prime] in
theorem PairCut.movable (E:PairCut p a m D z)
    (hx:x<p^a) (hy:y<p^a) (xy:x≠y) (R:Shallower p a m z x y):
    ∃d≤D,Fast p a d z x y ∧ DeepAt p a m d z y:=by
  obtain ⟨d,L,F,K⟩:=E _ hx _ hy xy
  exact ⟨d,L,F,K.elim (R d) id⟩

#print axioms PairCut.movable

end Divide

end Chain

end Torus
