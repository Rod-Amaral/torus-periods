import TorusFiveDuoGradient
namespace Torus.Mirror.Spin.Duo
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Torus.Chord Polynomial
variable {D:Curve p}
local notation "P" => Polynomial (ZMod p)

variable {Q R U H:Polynomial (ZMod p)}
theorem identity (e:mask S*(Q^m-R^m)=(X^p-X)*H) {c:F}
    (deg:H.natDegree≤S.card) (q:Q.natDegree=2) (r:R.natDegree=2)
    (u:∀x∈T,eval x Q^m=c ∧ eval x R^m=c) (wide:S.card+4<T.card) :
    C c*cross S m Q R + H*Q*R=0:=by
  by_contra n
  apply wide.not_ge
  apply le_trans (card_le_degree_of_subset_roots (p:=C c*cross S m Q R+H*Q*R) ?_)
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans ((degree_cross _ _ q r).trans (by omega))
    apply natDegree_mul_le.trans
    have d:(H*Q).natDegree≤H.natDegree+Q.natDegree:=natDegree_mul_le
    omega
  intro x hx
  apply (mem_roots n).mpr
  rw [IsRoot.def,eval_add,eval_mul,eval_C]
  exact relate e (u x hx).1 (u x hx).2

theorem agree (hp:2<p) (odd:2*m+1=p) (q:Q.natDegree=2) (r:R.natDegree=2)
    (qm:Q.Monic) (rm:R.Monic) (sf:Squarefree Q)
    (ok:∀x∉S,eval x Q^m=shade T x ∧ eval x R^m=shade T x)
    (a:2*S.card+4<T.card) (b:2*S.card+4+T.card<p) : R=Q:=by
  have h (x:F) (hx:x∉S) : eval x (Q^m-R^m)=0:=by
    rw [eval_sub,eval_pow,eval_pow,(ok x hx).1,(ok x hx).2,sub_self]
  have z:(Q^m-R^m).natDegree<p:=by
    apply lt_of_le_of_lt (natDegree_sub_le _ _) _
    rw [natDegree_pow,natDegree_pow,q,r];omega
  obtain ⟨H,e,deg⟩:=quotient h z
  have l:=identity (T:=T \ S) (c:= -1) e deg q r (fun x hx=>by
    obtain ⟨u,n⟩:=mem_sdiff.mp hx
    simpa only [shade,u,↓reduceIte] using ok x n) (by
      have:=card_le_card_sdiff_add_card (s:=T) (t:=S)
      omega)
  have f:=identity (T:=univ \ (T∪S)) (c:=1) e deg q r (fun x hx=>by
    have w:=mem_sdiff.mp hx
    have u:x∉T:=fun y=>w.2 (mem_union_left _ y)
    have n:x∉S:=fun y=>w.2 (mem_union_right _ y)
    simpa only [shade,u,↓reduceIte] using ok x n) (by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
      have :=card_union_le T S
      omega)
  rw [map_neg,map_one] at l
  rw [map_one] at f
  have j:C (2:F)*(H*Q*R)=0:=by
    rw [map_ofNat]
    linear_combination l+f
  have hh:H=0:=by
    simpa only [mul_eq_zero,C_eq_zero,two_ne hp,qm.ne_zero,rm.ne_zero,or_false,false_or] using j
  rw [hh,mul_zero] at e
  have same:=sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mono S).ne_zero)
  apply eq_of_monic_of_dvd_of_natDegree_le qm rm _ (by omega)
  have nz:m≠0:=by omega
  exact (sf.dvd_pow_iff_dvd nz).mp (by rw [←same];exact dvd_pow_self Q nz)

#print axioms agree

end
end Torus.Mirror.Spin.Duo
