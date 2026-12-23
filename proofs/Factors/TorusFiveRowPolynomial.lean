import TorusFiveRowDiscriminant
namespace Torus.RowGraph
open Finset Torus.Tree
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y s : ZMod p}

open Polynomial
noncomputable section

def gaps (f : F → F) (x : F) : F[X] :=
  ∏ t ∈ absent f x, (X-C t)

theorem Oblique.gaps_size (h : Oblique f) (x : F) :
    (gaps f x).natDegree=defects f x+1 := by
  rw [gaps,natDegree_prod_of_monic _ _ (fun t _ => monic_X_sub_C t)]
  simp [h.missing_size]

theorem gaps_monic (f : F→F) (x : F) : (gaps f x).Monic :=
  monic_prod_X_sub_C id (absent f x)

theorem gaps_eval (f : F→F) (x s : F) : eval s (gaps f x) = factors f x s := by
  simp [gaps,factors,eval_prod]

theorem cancel_top {g k : F[X]} (gm : g.Monic) (km : k.Monic)
    (ne : g-k≠0) (e : g.natDegree=k.natDegree) :
    (g-k).natDegree<g.natDegree := by
  have le := natDegree_sub_le g k
  rw [←e,max_self] at le
  apply lt_of_le_of_ne le
  intro hi
  apply leadingCoeff_ne_zero.mpr ne
  rw [leadingCoeff,hi,coeff_sub,gm.coeff_natDegree,e,km.coeff_natDegree,sub_self]

def obstruction (f : F→F) (x u v : F) : F[X] :=
  (gaps f x)^2 - ((X-C u)^2-C v)*X^(2*defects f x)

theorem Oblique.bounded (h : Oblique f) (hx : x∉regular f) (u v : F) :
    obstruction f x u v≠0 ∧ (obstruction f x u v).natDegree ≤ 2*defects f x+1 := by
  have pos : 0<defects f x := Nat.sub_pos_of_lt (lt_of_not_ge (mt regular_iff.mpr hx))
  have ne : obstruction f x u v≠0 := by
    intro he
    have e := congrArg (eval (0:F)) he
    simp only [obstruction,eval_sub,eval_pow,gaps_eval,eval_mul,eval_X,
      zero_pow (show 2*defects f x≠0 by omega),mul_zero,sub_zero,eval_zero] at e
    exact (pow_ne_zero 2 (h.nonzero hx)) e
  have less : (C v).natDegree < ((X-C u)^2).natDegree := by
    rw [natDegree_C,natDegree_pow,natDegree_X_sub_C];decide
  have mon : ((X-C u)^2-C v).Monic :=
    ((monic_X_sub_C u).pow 2).sub_of_left (degree_lt_degree less)
  have size := cancel_top ((gaps_monic f x).pow 2)
    (mon.mul (monic_X_pow (2*defects f x))) ne (by
      rw [natDegree_pow,h.gaps_size,natDegree_mul mon.ne_zero (by simp),
        natDegree_sub_eq_left_of_natDegree_lt less,natDegree_pow,natDegree_X_sub_C,
        natDegree_X_pow]
      omega)
  rw [natDegree_pow,h.gaps_size] at size
  refine ⟨ne,?_⟩
  unfold obstruction
  omega

#print axioms Oblique.bounded
end
end Torus.RowGraph
