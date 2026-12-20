import TorusFiveAvoids

/-! No value of the third digit occurs in three whole rows. -/
namespace Torus.Five.Profile.Stable
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {G H : Band T 0} (P : Stable G) (Q : Stable H)

include P Q in
theorem large (ht : Valid T) (diff : (H.t:K) ≠ G.t) (same : H.a=G.a)
    (other : H.Changes) : 3 ≤ (bins G.A).card := by
  apply many_bins
  intro c
  by_contra! h
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Slice.get_three _ h
  have a : G.A i=c := (mem_filter.mp hi).2
  have b : G.A j=c := (mem_filter.mp hj).2
  have d : G.A k=c := (mem_filter.mp hk).2
  obtain ⟨r,hr⟩ := other (H.A 0)
  let v (l : K) := (H.A l-c)/((H.t:K)-G.t)
  have vn (l : K) : v l ≠ 0 := div_ne_zero (sub_ne_zero.mpr
    (by rw [← a];exact P.apart Q ht diff same i l)) (sub_ne_zero.mpr diff)
  have vr : v r ≠ v 0 := by
    intro e
    have q := congrArg (fun z : K => z*((H.t:K)-G.t)) e
    simp only [v,div_mul_cancel₀ _ (sub_ne_zero.mpr diff)] at q
    exact hr (sub_left_inj.mp q)
  let S : Finset K := {v r,v 0,0}
  have outside (u w : K) (uw : u ≠ w) (hu : G.A u=c) (hw : G.A w=c) :
      sec P.B u w ∉ S := by
    have nz : sec P.B u w ≠ 0 := div_ne_zero
      (sub_ne_zero.mpr (P.different ht uw.symm (hw.trans hu.symm))) (sub_ne_zero.mpr uw.symm)
    simp only [S,mem_insert,mem_singleton]
    rintro (e|e|e)
    · exact P.avoids ht diff same uw hu hw r e
    · exact P.avoids ht diff same uw hu hw 0 e
    exact nz e
  have ab := P.angle ht (b.trans a.symm) (d.trans a.symm) ij.symm ik.symm jk
  have ac := P.angle ht (a.trans b.symm) (d.trans b.symm) ij jk.symm ik
  rw [sec_equal P.B j i] at ac
  have bc := P.angle ht (a.trans d.symm) (b.trans d.symm) ik jk ij
  rw [sec_equal P.B k i,sec_equal P.B k j] at bc
  have size : S.card=3 := by
    unfold S
    rw [card_insert_of_notMem (by simp [vr,vn]),card_pair (vn 0)]
  have ub := card_le_card (subset_univ (insert (sec P.B i j)
    (insert (sec P.B i k) (insert (sec P.B j k) S))))
  rw [card_insert_of_notMem (by simp [ab,ac,outside _ _ ij a b]),
    card_insert_of_notMem (by simp [bc,outside _ _ ik a d]),
    card_insert_of_notMem (outside _ _ jk b d),size,card_univ,ZMod.card] at ub
  omega

#print axioms large
end Torus.Five.Profile.Stable
