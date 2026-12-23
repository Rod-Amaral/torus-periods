import TorusFiveArborPivotCurvePick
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

namespace Twins
open Examples Torus.Compression.Pivot.Rows

omit [Fact p.Prime] in
theorem apart (hx:x<p) (hy:y<p) (N:x≠y):Exact p 0 ((y:ℤ)-x):=by
  refine ⟨by simp,?_⟩
  rw [zero_add,pow_one,←Int.modEq_iff_dvd,Int.natCast_modEq_iff]
  exact fun E=>N (E.eq_of_lt_of_lt hx hy)

theorem clashes (hx:x<p) (hy:y<p) (N:x≠y):
    Clash p 1 (select p) (fun _=>1) x y ↔ x+y=p:=by
  constructor
  · intro E
    have B:Examples.sq p x=Examples.sq p y:=by
      by_contra K
      apply E.1
      intro j J _ A
      apply K
      exact sq_iff.mp (((firstDigit p y).sub (firstDigit p x)).dvd_iff.mp
        ((dvd_pow_self _ (by omega:j+1≠0)).trans A))
    simpa only [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using
      twins (by rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]:x%p≠y%p) B
  intro E
  have B:Examples.sq p x=Examples.sq p y:=by
    change (x:ℤ)^2≡(y:ℤ)^2 [ZMOD p]
    rw [Int.modEq_iff_dvd]
    exact ⟨(y:ℤ)-x,by rw [←E,Int.natCast_add];ring⟩
  have U:¬Fast p 1 1 (select p) x y:=by
    intro K
    apply K 0 (by decide) (apart hx hy N)
    rw [zero_add,pow_one]
    exact ((firstDigit p y).sub (firstDigit p x)).dvd_iff.mpr (sq_iff.mpr B)
  exact ⟨U,U⟩

theorem passes (p:ℕ) [Fact p.Prime]:
    Selection p 1 2 3 (curve p) (select p) (fun _=>1):=by
  refine ⟨congruent _,?_,fun _ _=>by decide,fun _ X=>deep (by simpa using X),short _,?_,?_⟩
  · intro i _
    exact ⟨pick p i,small _ _,by rw [pow_one];exact (chosen p i).symm,rfl⟩
  · intro i I j J ij _ T
    rw [pow_one] at I J
    exact ij (T.eq_of_lt_of_lt I J)
  intro i I j J l L ij il jl A B _
  rw [pow_one] at I J L
  have:= (clashes I J ij).mp A
  have:= (clashes J L jl).mp B
  omega

theorem fails (odd:2<p) (D:ℕ):¬Choices p 1 2 D (curve p):=by
  intro E
  have X:1<p:=(prime p).one_lt
  have Y:p-1<p:=by omega
  obtain ⟨u,_,U,A⟩:=E 1 (by rwa [pow_one])
  have K:Shallower p 1 2 (curve p) 1 (p-1):=by
    intro d T
    exact (deep Y).lower (le_of_not_gt (fun M=>varied X (T.lower M)))
  obtain ⟨d,_,F,S⟩:=A (p-1) (by rwa [pow_one]) (by omega) K
  have Q:d≤1:=le_of_not_gt (fun M=>varied Y (F.lower M))
  have V:Examples.sq p u=Examples.sq p (p-1):=by
    rw [pow_one] at U
    rw [←sq_congr (show 1%p=u%p from U)]
    change (↑(1:ℕ):ℤ)^2≡(↑(p-1:ℕ):ℤ)^2 [ZMOD p]
    rw [Int.modEq_iff_dvd,Int.natCast_sub (by omega:1≤p),Int.natCast_one]
    exact ⟨(p:ℤ)-2,by ring⟩
  exact S _ (by decide:0<1) (apart X Y (by omega))
    ((pow_dvd_pow _ (by omega:0+d≤2)).trans (tie V))

theorem matching (p:ℕ) [Fact p.Prime] (odd:2<p):
    ∃z,Feasible p 2 6 z ∧ Works p 1 2 3 z ∧
      (∀D,¬Choices p 1 2 D z) ∧ (∀x<p,¬DeepAt p 1 2 2 z x):=
  ⟨curve p,feasible,⟨_,_,passes p⟩,fails odd,fun _ X=>varied X⟩

#print axioms clashes
#print axioms passes
#print axioms fails
#print axioms matching

end Twins

end Divide

end Chain

end Torus
