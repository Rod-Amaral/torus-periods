import TorusFiveArborTiltCoincide
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Near
open Transversal Strips
variable {x y:ℤ} {i j:ι} {W:Finset ι}

theorem planarRows (hp:p.Prime) (H:Bound p f V) (big:p+2≤V.card)
    (hi:i∈V) (hj:j∈V) (ne:digit p f i≠digit p f j):
    ∀l∈V,digit p f l=digit p f i ∨ digit p f l=digit p f j:=by
  let _:Fact p.Prime:=⟨hp⟩
  intro l hl
  by_contra! h
  have P:i≠j:=fun e=>ne (congrArg (digit p f) e)
  have Q:i≠l:=fun e=>h.1 (congrArg (digit p f) e.symm)
  have R:j≠l:=fun e=>h.2 (congrArg (digit p f) e.symm)
  have sub:({i,j,l}:Finset ι)⊆V:=by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hi,hj,hl⟩
  obtain ⟨W,A,B,C⟩:=exists_subsuperset_card_eq sub
    (by rw [threeSize P Q R];have:=hp.two_le;omega) big
  apply plotIn H big ⟨i,hi,j,hj,ne⟩ B C
  simp only [insert_subset_iff,singleton_subset_iff] at A
  rw [←threeSize ne h.1.symm h.2.symm]
  apply card_le_card
  simp only [insert_subset_iff,singleton_subset_iff]
  exact ⟨mem_image.mpr ⟨⟨i,A.1⟩,mem_univ _,rfl⟩,mem_image.mpr ⟨⟨j,A.2.1⟩,mem_univ _,rfl⟩,
    mem_image.mpr ⟨⟨l,A.2.2⟩,mem_univ _,rfl⟩⟩

theorem fewRows (hp:p.Prime) (ha:0<a) (H:Bound (p^a) f V)
    (big:2*p^a+2≤V.card+p) (hi:i∈V) (hj:j∈V) (ne:digit p f i≠digit p f j):
    ∀l∈V,digit p f l=digit p f i ∨ digit p f l=digit p f j:=by
  by_cases e:a=1
  · rw [e,pow_one] at big H
    exact planarRows hp H (by omega) hi hj ne
  have X:2*p≤p^a:=by
    apply le_trans _ (Nat.pow_le_pow_right hp.pos (show 2≤a by omega))
    rw [sq];exact Nat.mul_le_mul_right _ hp.two_le
  exact twoDigits hp ha H (by omega) hi hj ne

theorem separate (hp:p.Prime) (ha:0<a) (H:Bound (p^a) f V)
    (big:2*p^a+2≤V.card+p)
    (hi:i∈V) (hj:j∈V) (ne:digit p f i≠digit p f j):Split p a f V:=by
  have L:=fewRows hp ha H big hi hj ne
  refine ⟨fun x=>decide (digit p f x=digit p f i),?_⟩
  intro x hx y hy xy e
  have D:digit p f x=digit p f y:=by
    have X:=L x hx
    have Y:=L y hy
    simp only [decide_eq_decide] at e
    grind
  apply nearApart hp ha H (by omega) hx hy xy D
  by_cases v:digit p f x=digit p f i
  · exact ⟨_,hj,by rw [v];exact ne⟩
  exact ⟨_,hi,v⟩

#print axioms planarRows
#print axioms separate

end Near

end Torus.Projection
