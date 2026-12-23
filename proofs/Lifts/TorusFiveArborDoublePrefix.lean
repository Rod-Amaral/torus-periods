import TorusFiveArborDoubleFork
namespace Torus.Projection.Box.Cycle.Pattern
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {r h l t:ℕ} {u v w u₁ v₁ w₁:ℕ→Bool}
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

def put (h:ℕ) (u v:Word):Word:=fun i=>if i<h then u i else v (i-h)

theorem Fork.extend (l:ℕ) (F:Fork h u v w):
    Fork (h+l) (put h u u₁) (put h v v₁) (put h w w₁):=by
  obtain ⟨i,H,G,J⟩:=F
  refine ⟨⟨i.val,by omega⟩,?_,?_,?_⟩
  · simpa only [put,ite_eq_left i.isLt] using H
  · simpa only [put,ite_eq_left i.isLt] using G
  intro j
  have E:j.val<h:=j.isLt.trans i.isLt
  simpa only [put,ite_eq_left E] using J j

theorem Fork.after (h:ℕ) (u:Word) (F:Fork l u₁ v₁ w₁):
    Fork (h+l) (put h u u₁) (put h u v₁) (put h u w₁):=by
  obtain ⟨i,H,G,J⟩:=F
  refine ⟨⟨h+i.val,by omega⟩,?_,?_,?_⟩
  · simpa [put] using H
  · simpa [put] using G
  intro j
  by_cases K:j.val<h
  · simp [put,K]
  have E:j.val-h< i.val:=by have:=j.isLt;change j.val<h+i.val at this;omega
  simpa only [put,ite_eq_right K] using J ⟨_,E⟩

theorem pair (H:∃i<h,u i≠w i):Fork h u u w:=by
  let i:=Nat.find H
  obtain ⟨T,E⟩:=Nat.find_spec H
  refine ⟨⟨i,T⟩,rfl,E,fun j=>⟨rfl,?_⟩⟩
  exact Classical.byContradiction fun Q=>Nat.find_min H j.isLt ⟨j.isLt.trans T,Q⟩

theorem bits {a b:ℕ} (X:a<2^h) (Y:b<2^h) (N:a≠b):∃i<h,a.testBit i≠b.testBit i:=by
  by_contra! H
  apply N
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases E:i<h
  · exact H i E
  have L:2^h≤2^i:=Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (X.trans_le L),Nat.testBit_lt_two_pow (Y.trans_le L)]

theorem triple (H:∃i<h,u i≠w i):Fork h u v w ∨ Fork h v w u ∨ Fork h w u v:=by
  have X:∃i<h,¬(u i=v i ∧ u i=w i):=by
    obtain ⟨i,E,F⟩:=H
    exact ⟨i,E,fun J=>F J.2⟩
  let i:Fin h:=⟨Nat.find X,(Nat.find_spec X).1⟩
  have G:¬(u i=v i ∧ u i=w i):=(Nat.find_spec X).2
  have K (j:Fin i.val):u j=v j ∧ u j=w j:=
    Classical.byContradiction fun Z=>Nat.find_min X j.isLt ⟨j.isLt.trans i.isLt,Z⟩
  by_cases E:u i=v i
  · exact Or.inl ⟨i,E,fun D=>G ⟨E,D⟩,K⟩
  by_cases D:v i=w i
  · exact Or.inr (Or.inl ⟨i,D,Ne.symm E,fun j=>
      ⟨(K j).1.symm.trans (K j).2,(K j).1.symm⟩⟩)
  have L:w i=u i:=by cases X₁:u i <;> cases X₂:v i <;> cases X₃:w i <;> simp_all
  exact Or.inr (Or.inr ⟨i,L,Ne.symm D,fun j=>
    ⟨(K j).2.symm,(K j).2.symm.trans (K j).1⟩⟩)

#print axioms triple

end Torus.Projection.Box.Cycle.Pattern
