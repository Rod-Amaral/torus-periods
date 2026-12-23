import TorusFiveArborChoice729
import TorusFiveArborWindowPeriod
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

/-- A group covers all lifts of one local column. At equal horizontal
digits beyond a, the vertical coordinates gain d+1 more digits. -/
structure Group (p a m d:ℕ) (q:κ→Point):Prop where
  same:∀u v,(q u).1≡(q v).1 [ZMOD (p:ℤ)^a]
  covers:∀u X,(q u).1≡X [ZMOD (p:ℤ)^a] → ∃v,(q v).1≡X [ZMOD (p:ℤ)^m]
  stable:∀u v t,a≤t → t<m → (q u).1≡(q v).1 [ZMOD (p:ℤ)^t] →
    (q u).2≡(q v).2 [ZMOD (p:ℤ)^(t+d+1)]

def Gap (p a d:ℕ) (A B:Point):Prop:=
  ∃j<a,(p:ℤ)^j∣B.1-A.1 ∧ ¬(p:ℤ)^(j+d+1)∣B.2-A.2

omit [Fact p.Prime] in
theorem Gap.symm (G:Gap p a d A B):Gap p a d B A:=by
  obtain ⟨j,J,K,L⟩:=G
  refine ⟨j,J,?_,?_⟩
  · rw [←neg_sub];exact dvd_neg.mpr K
  rw [←neg_sub];exact mt dvd_neg.mp L

omit [Fact p.Prime] in
theorem Gap.up (G:Gap p a d A B) (h:d≤D):Gap p a D A B:=by
  obtain ⟨j,J,K,L⟩:=G
  exact ⟨j,J,K,fun Q=>L ((pow_dvd_pow _ (by omega:j+d+1≤j+D+1)).trans Q)⟩

omit [Fact p.Prime] in
theorem Gap.change (G:Gap p a d A B) (X:B.1≡C.1 [ZMOD (p:ℤ)^a])
    (Y:B.2≡C.2 [ZMOD (p:ℤ)^(a+d)]):Gap p a d A C:=by
  obtain ⟨j,J,K,L⟩:=G
  exact ⟨j,J,((X.sub_right _).of_dvd (pow_dvd_pow _ J.le)).dvd_iff.mp K,
    mt ((Y.sub_right _).of_dvd (pow_dvd_pow _ (by omega:j+d+1≤a+d))).dvd_iff.mpr L⟩

omit [Fact p.Prime] in
theorem Group.replace (E:Group p a m d q) (am:a<m) (G:Gap p a d A (q u)) (v:κ):
    Gap p a d A (q v):=
  G.change (E.same u v) ((E.stable _ _ a le_rfl am (E.same u v)).of_dvd
     (pow_dvd_pow _ (Nat.le_succ _)))

theorem Gap.adjustable (G:Gap p a d A B)
    (Q:B.1-A.1≡R*U [ZMOD (p:ℤ)^a])
    (Z:B.2-A.2≡R*V [ZMOD (p:ℤ)^(a+d)]):Adjustable p a d U V:=by
  obtain ⟨j,J,K,L⟩:=G
  exact adjust (R:=R) J ((Q.of_dvd (pow_dvd_pow _ J.le)).dvd_iff.mp K)
    (mt (Z.of_dvd (pow_dvd_pow _ (by omega:j+d+1≤a+d))).dvd_iff.mpr L)

#print axioms Group.replace
#print axioms Gap.adjustable

end Torus.Compression
