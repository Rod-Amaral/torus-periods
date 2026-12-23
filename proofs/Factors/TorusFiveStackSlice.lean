import TorusFiveStackRule
namespace Torus.Stack
open Finset Strips
open scoped Classical
variable {a b c d m n p q : ℕ} {I : Type} [Fintype I] {f : I→Point}


noncomputable def portion (f : I→Point) (t:ZMod c) := univ.filter (fun i => col c (f i)=t)

theorem part {i : I} {t:ZMod c} : i∈portion f t ↔ col c (f i)=t := by
  simp [portion]

theorem fixed_col {A B C : Point}
    (l : col c B=col c A) (r : col c C=col c A) : Line c d A B C := by
  refine ⟨B.2-A.2,C.2-A.2,0,1,?_,by simp,?_,by simp⟩
  · simpa using ((ZMod.intCast_eq_intCast_iff _ _ c).mp l).sub_right A.1
  simpa using ((ZMod.intCast_eq_intCast_iff _ _ c).mp r).sub_right A.1

theorem Uniform.cap (h:Uniform (a*c) (b*d) f) (co:(a*b).Coprime (c*d)) (t:ZMod c) :
    Cap a b (fun i : portion f t => f i.val) := by
  have inj := Subtype.val_injective (p:=fun i => i∈portion f t)
  have x (i:portion f t) := part.mp i.property
  intro i j k ij ik jk L
  exact h.2 _ _ _ (inj.ne ij) (inj.ne ik) (inj.ne jk)
    ((Torus.split co _ _ _).mpr ⟨L,fixed_col ((x j).trans (x i).symm) ((x k).trans (x i).symm)⟩)

theorem Uniform.mass (h:Uniform a b f) : HasCap a b (2*a) := by
  let e := (Fintype.equivFinOfCardEq h.1).symm
  exact ⟨fun i=> f (e i), fun _ _ _ ij ik jk=>h.2 _ _ _
    (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)⟩

theorem Uniform.slice (h:Uniform (a*c) (b*d) f) (co:(a*b).Coprime (c*d))
    (ha:0<a) (hc:0<c) (t:ZMod c) :
    Uniform a b (fun i : portion f t => f i.val) := by
  let _ : NeZero c:=⟨hc.ne'⟩
  have upper (u) (_:u∈(univ:Finset (ZMod c))) : (portion f u).card ≤ 2*a := by
    let e := (equivFin (portion f u)).symm
    exact row_bound ha ⟨fun i=> f (e i),fun _ _ _ ij ik jk=>h.cap co u _ _ _
      (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)⟩
  have count : ∑ u:ZMod c, (portion f u).card=∑ _u:ZMod c, 2*a := by
    unfold portion
    rw [sum_card_fiberwise_eq_card_filter univ univ (fun i=>col c (f i))]
    simp [h.1,ZMod.card]
    ring
  exact ⟨(Fintype.card_coe _).trans ((sum_eq_sum_iff_of_le upper).mp count t (mem_univ _)),
    h.cap co t⟩

#print axioms Uniform.slice
end Torus.Stack
