import TorusFiveSquareTotal
import TorusFiveSquareStitch
import TorusFiveSquareFull
namespace Torus.Sixteen
open Finset
open scoped Classical
variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

theorem resolve (S:Finset U) (n:3≤S.card) (d:U) : ∃x∈S,x+d∈S:=by
  by_contra! h
  have E:Disjoint S (S.image (fun x=>x+d)):=by
    apply disjoint_left.mpr
    intro x hx g
    obtain ⟨y,hy,rfl⟩:=mem_image.mp g
    exact h y hy hx
  have L:=card_le_univ (S∪S.image (fun x=>x+d))
  rw [card_union_of_disjoint E,card_image_of_injective _ (add_left_injective d),
    show Fintype.card U=4 by decide] at L
  omega

variable (B:Board)
theorem Board.mem (i:I) (f g:U) : i ∈ B.cell f g ↔ B.top i=f ∧ B.mark i=g:=by
  simp [cell,suit]

theorem Board.unique (h:¬B.gap f g) : Set.InjOn B.bit (↑(B.cell f g)):=by
  intro i hi j hj eq
  obtain ⟨u,v⟩:=(B.mem _ _ _).mp hi
  obtain ⟨a,b⟩:=(B.mem _ _ _).mp hj
  by_contra ne
  have e:=B.need_gap (a.trans u.symm) (b.trans v.symm) eq.symm ne
  rw [u,v] at e;exact h e

theorem Board.hatch (h:¬B.gap f g) (m:2≤B.cnt f g) : ∃e:U,e≠0 ∧ B.dbl f g e:=by
  obtain ⟨i,hi,j,hj,n⟩:=one_lt_card.mp (show 1<(B.cell f g).card from m)
  have ne:B.bit j≠B.bit i:=fun eq=>n (B.unique h hi hj eq.symm)
  obtain ⟨u,v⟩:=(B.mem _ _ _).mp hi
  obtain ⟨a,b⟩:=(B.mem _ _ _).mp hj
  exact ⟨B.bit j-B.bit i,sub_ne_zero.mpr ne,i,j,u,a,v,b,(add_sub_cancel _ _).symm⟩

theorem Board.triangle (h:¬B.gap f g) (m:3≤B.cnt f g) (_hd:d≠0) : B.dbl f g d:=by
  have n:3≤((B.cell f g).image B.bit).card:=by rw [card_image_of_injOn (B.unique h)];exact m
  obtain ⟨x,hx,hy⟩:=resolve _ n d
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
  obtain ⟨j,hj,s⟩:=mem_image.mp hy
  obtain ⟨u,v⟩:=(B.mem _ _ _).mp hi
  obtain ⟨a,b⟩:=(B.mem _ _ _).mp hj
  exact ⟨i,j,u,a,v,b,s⟩

theorem Board.small (m:4≤B.cnt f g) (q:∀d:U,d≠0→0<B.n (f+d)) : False:=by
  have h:¬B.gap f g:=by
    rintro ⟨_,d,hd,z,_⟩;exact (q d hd).ne' z
  apply B.coplanar (f:=f) (g:=g) _ q
  have n:(B.cell f g).image B.bit=univ:=by
    apply eq_univ_of_card
    rw [card_image_of_injOn (B.unique h)]
    exact le_antisymm (by rw [←card_image_of_injOn (B.unique h)];exact card_le_univ _)
      (by rw [show Fintype.card U=4 by decide];exact m)
  intro x
  obtain ⟨i,hi,e⟩:=mem_image.mp (show x ∈ (B.cell f g).image B.bit by rw [n];simp)
  exact ⟨i,((B.mem _ _ _).mp hi).1,((B.mem _ _ _).mp hi).2,e⟩

theorem Board.permit (h:B.dbl f g d) (hd:d≠0) :
    B.thin (f+d) d ∧ B.n (f+d)+2*B.cnt f (g+d)≤4:=by
  refine ⟨B.narrow hd h,?_⟩
  obtain ⟨i,j,hi,hj,mi,mj,q⟩:=h
  have E:=B.tight (hj.trans hi.symm) (mj.trans mi.symm) q hd
  rw [hi,mi] at E
  omega

#print axioms Board.small

end Torus.Sixteen
