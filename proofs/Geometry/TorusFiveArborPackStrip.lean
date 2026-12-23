import TorusFiveArborPackBudget
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

omit [Fact p.Prime] in
theorem transferGap (G:Gap p a D (X,Y) (U,V)) (L:Y≡R [ZMOD (p:ℤ)^b])
    (M:V≡T [ZMOD (p:ℤ)^b]) (N:¬Y≡V [ZMOD (p:ℤ)^b]):
    Gap p a D (X,R) (U,T):=by
  obtain ⟨j,J,K,H⟩:=G
  refine ⟨j,J,K,?_⟩
  intro Z
  rcases le_total b (j+D+1) with Q|Q
  · exact N (L.trans ((Int.modEq_iff_dvd.mpr ((pow_dvd_pow _ Q).trans Z)).trans M.symm))
  exact H (Int.modEq_iff_dvd.mp ((L.of_dvd (pow_dvd_pow _ Q)).trans
    ((Int.modEq_iff_dvd.mpr Z).trans (M.symm.of_dvd (pow_dvd_pow _ Q)))))

omit [Fact p.Prime] in
theorem keepsPrefix (G:Gap p (t+a) D (X,Y) (U,V)) (L:Y≡V [ZMOD (p:ℤ)^(D+t)]):
    X≡U [ZMOD (p:ℤ)^t]:=by
  obtain ⟨j,_,K,H⟩:=G
  by_cases Q:t≤j
  · exact Int.modEq_iff_dvd.mpr ((pow_dvd_pow _ Q).trans K)
  exact False.elim (H ((pow_dvd_pow _ (by omega:j+D+1≤D+t)).trans (Int.modEq_iff_dvd.mp L)))

theorem strip (R T:ℤ):
    Gap p (t+a) D (R+(p:ℤ)^t*X,T+(p:ℤ)^(D+t)*Y)
      (R+(p:ℤ)^t*U,T+(p:ℤ)^(D+t)*V) ↔ Gap p a 0 (X,Y) (U,V):=by
  have P:(p:ℤ)≠0:=Int.natCast_ne_zero.mpr (prime p).ne_zero
  have H (j:ℕ):((p:ℤ)^(t+j)∣p^t*U-p^t*X ∧
      ¬(p:ℤ)^(t+j+D+1)∣p^(D+t)*V-p^(D+t)*Y) ↔
      ((p:ℤ)^j∣U-X ∧ ¬(p:ℤ)^(j+0+1)∣V-Y):=by
    rw [←mul_sub,←mul_sub,show t+j+D+1=D+t+(j+0+1) by omega,pow_add _ t j,
      pow_add _ (D+t),Int.mul_dvd_mul_iff_left (pow_ne_zero _ P),
      Int.mul_dvd_mul_iff_left (pow_ne_zero _ P)]
  simp only [Gap,add_sub_add_left_eq_sub]
  constructor
  · rintro ⟨j,J,K,N⟩
    have Q:t≤j:=by
      by_contra! L
      apply N
      rw [←mul_sub]
      exact (pow_dvd_pow _ (by omega:j+D+1≤D+t)).trans (dvd_mul_right _ _)
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le Q
    exact ⟨j,by omega,(H j).mp ⟨K,N⟩⟩
  rintro ⟨j,J,K⟩
  exact ⟨t+j,by omega,(H j).mpr K⟩

#print axioms strip

end Packing

end Torus.Compression
