import TorusFiveArborCopiesRestrict
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ}
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

variable {F:Fin t×Fin m→Point}

theorem distinct (M:2≤m) (T:2≤t) (H:Valid m n t F):Function.Injective (shade m n F):=by
  intro i j E
  obtain ⟨x,_,U⟩:=exists_mem_notMem_of_card_lt_card
    (show ({i.1}:Finset (Fin t)).card<univ.card by simp;omega)
  simp only [mem_singleton] at U
  let k:=if i.1=j.1 then x else j.1
  have K:i.1≠k:=by unfold k;split <;> grind
  have G:=H.family
  have L:=G.free _ (mem_univ _) _ (mem_univ _) K
  have N:2<(part m i.1∪part m k).card:=by
    rw [card_union_of_disjoint (G.split _ (mem_univ _) _ (mem_univ _) K),
      G.size _ (mem_univ _),G.size _ (mem_univ _)]
    omega
  have A:j∈part m i.1∪part m k:=by
    simp only [mem_union,mem_part,k]
    split <;> grind
  have L₁:safe m n F (part m i.1∪part m k):=by convert L using 1;congr 3;exact Subsingleton.elim _ _
  exact inject N L₁ (mem_union_left _ (mem_part.mpr rfl)) A E

theorem projected [Fintype ι] [Fintype κ] {g:κ→Point} {e:ι→κ}
    (H:Function.Surjective e) (J:Function.Injective (shade r s g))
    (X:∀i,(f i).1 ≡ (g (e i)).1 [ZMOD r])
    (Y:∀i,(f i).2 ≡ (g (e i)).2 [ZMOD s]):
    (support r s f).card=Fintype.card κ:=by
  have E:support r s f=support r s g:=by
    ext x
    constructor
    · intro I
      obtain ⟨i,_,rfl⟩:=mem_image.mp I
      exact mem_image.mpr ⟨e i,mem_univ _,Prod.ext (X i).symm (Y i).symm⟩
    intro I
    obtain ⟨j,_,rfl⟩:=mem_image.mp I
    obtain ⟨i,rfl⟩:=H j
    exact mem_image.mpr ⟨i,mem_univ _,Prod.ext (X i) (Y i)⟩
  rw [E,support,card_image_of_injective _ J,card_univ]

theorem tensor {g:Fin t→Point}
    (M:2≤m) (T:2<t) (C:(r*s).Coprime (m*n)) (G:Cap r s g) (H:Valid m n t F):
    ∃f:Fin t×Fin m→Point,Cap (r*m) (s*n) f ∧ (support r s f).card=t ∧
      (support m n f).card=t*m:=by
  choose f A B X Y using fun i:Fin t×Fin m=>glue C (g i.1) (F i)
  refine ⟨f,?_,?_,?_⟩
  · intro i j l I J L D
    obtain ⟨U,V⟩:=(Torus.split C _ _ _).mp D
    obtain ⟨P,Q,R⟩:=H i j l I J L (line_congr (X i) (Y i) (X j) (Y j) (X l) (Y l) V)
    exact G _ _ _ P Q R (line_congr (A i) (B i) (A j) (B j) (A l) (B l) U)
  · have K:Function.Injective (shade r s g):=by
      have W:safe r s g univ:=fun i _ j _ l _=>G i j l
      exact fun _ _=>inject (by simpa using T) W (mem_univ _) (mem_univ _)
    simpa using projected (e:=Prod.fst) (fun j=>⟨(j,⟨0,by omega⟩),rfl⟩) K A B
  simpa using projected (e:=id) Function.surjective_id (distinct M T.le H) X Y

#print axioms tensor

end Torus.Projection.Box.Copies.Secant
