import TorusFiveSpinThrough
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Polynomial
variable {D:Curve p}

structure Chart (D:Curve p) (f g:F→F) : Prop where
  regular : ∀v,delta D v≠0 ↔ f v≠g v
  transfer : ∀t x v,hit D t x v→det (t,f t) (x,f x) (v,g v)=0

theorem chart (hp:2<p) (hf:Arc (Parabola.graph f)) (hg:Arc (Parabola.graph g)) :
    ∃D:Curve p,Chart D f g := by
  obtain ⟨A,B,E,na,h⟩:=Parabola.quadratic hp hf
  obtain ⟨a,b,c,n,r⟩:=Parabola.quadratic hp hg
  let D:Curve p:=⟨a/A,(b-B)/A,(c-E)/A,div_ne_zero n na⟩
  have he (v:F) : A*height D v=g v-B*v-E:=by
    rw [r]
    simp only [height,D]
    field_simp
    ring
  refine ⟨D,?_,?_⟩
  · intro v
    have d:A*delta D v=f v-g v:=by unfold delta;rw [h];linear_combination -he v
    conv_rhs => rw [←sub_ne_zero,←d]
    simp [na]
  intro t x v e
  have w:=he v
  rw [show height D v=_ from e] at w
  simp only [det,h]
  linear_combination -(x-t)*w

theorem few {D:Curve p} (ne:∃t:F,delta D t≠0) : (exceptions D).card≤2 := by
  let Q:Polynomial F:=X^2-(C D.a*X^2+C D.b*X+C D.c)
  have he (x:F):eval x Q=delta D x:=by simp [Q,delta,height]
  obtain ⟨t,h⟩:=ne
  have nz:Q≠0:=by intro e;apply h;rw [←he,e,eval_zero]
  have low:Q.natDegree≤2:=by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · rw [natDegree_X_pow]
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X];decide)
    rw [natDegree_C];decide
  apply le_trans _ low
  apply card_le_degree_of_subset_roots
  intro x hx
  exact (mem_roots nz).mpr ((he x).trans (mem_filter.mp hx).2)

def regular (f g:F→F):=univ.filter (fun v=>f v≠g v)

theorem mem_regular : x∈regular f g ↔ f x≠g x := by simp [regular]
theorem symm_regular (f g:F→F) : regular f g = regular g f := by
  ext x;rw [mem_regular,mem_regular];exact ne_comm

theorem Chart.few (c:Chart D f g) (ne:f≠g) : (exceptions D).card≤2 := by
  apply Spin.few
  by_contra! h
  exact ne (funext fun x=>Classical.byContradiction (fun e=>(c.regular x).mpr e (h x)))

#print axioms chart
end
end Torus.Mirror.Spin
