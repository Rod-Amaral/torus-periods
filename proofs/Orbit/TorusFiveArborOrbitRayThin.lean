import TorusFiveArborOrbitRayShear
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

variable [Fintype I] {d:(ZMod 3)→F} {g:(ZMod 3)→Fin t}

def strip (f:I→Point) (c a:F):=part univ (slope f c) a

structure Thin (f:I→Point) (w:I→Fin t) (c a:F) (z:Fin t):Prop where
  few:(strip f c a).card≤2
  mark:∀i,slope f c i=a→w i=z
  clean:∀i j:I,w i=w j→slope f c i=slope f c j→slope f c i≠a→i=j

theorem strip_small (H:Rainbow 3 (3^(b+1)) f w) (Y:i≠j) (E:w i=w j)
    (Q:slope f c i=slope f c j):(strip f c (slope f c i)).card≤2:=by
  have B:strip f c (slope f c i)⊆{i,j}:=by
    intro l L
    simpa using scarce H Y E Q (mem_part.mp L).2.symm
  exact (card_le_card B).trans (by simp [Y])

theorem strip_bound (H:Rainbow 3 (3^(b+1)) f w) (T:2≤t) (c a:F):(strip f c a).card≤t:=by
  by_cases B:Set.InjOn w (strip f c a:Set I)
  · rw [←card_image_of_injOn B]
    simpa using card_le_univ ((strip f c a).image w)
  unfold Set.InjOn at B
  push Not at B
  obtain ⟨i,X,j,Y,E,V⟩:=B
  have Q:=(mem_part.mp X).2
  rw [←Q]
  exact (strip_small H V E (Q.trans (mem_part.mp Y).2.symm)).trans T

theorem thin (H:Rainbow 3 (3^(b+1)) f w) (T:2≤t) (A:t+4<Fintype.card I)
    (W:¬Form b t (Fintype.card I)) (c:F):∃a z,Thin f w c a z:=by
  obtain ⟨i,j,Y,E,Q⟩:=collide H W c
  have S:=strip_small H Y E Q
  refine ⟨_,w i,⟨S,?_,?_⟩⟩
  · intro l L
    rcases scarce H Y E Q L.symm with rfl|rfl
    · rfl
    exact E.symm
  intro u v B R M
  by_contra K
  have G:=strip_small H K B R
  let V:=univ.erase (slope f c i)
  have L:slope f c u∈V:=mem_erase.mpr ⟨M,mem_univ _⟩
  have N:=sum_le_card_nsmul (V.erase (slope f c u)) (fun d=>(strip f c d).card) t
    (fun d _=>strip_bound H T c d)
  rw [card_erase_of_mem L,show V.card=2 by simp [V,card_erase_of_mem,ZMod.card],
    show 2-1=1 by rfl,one_smul] at N
  have C:=add_sum_erase V (fun d=>(strip f c d).card) L
  have D:=add_sum_erase univ (fun d=>(strip f c d).card) (mem_univ (slope f c i))
  have J:(∑d,(strip f c d).card)=Fintype.card I:=(Average.total univ _).trans card_univ
  unfold V at C N
  omega

end Torus.Near.Trit
