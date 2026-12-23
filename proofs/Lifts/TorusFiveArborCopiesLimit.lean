import TorusFiveArborCopiesFibre
namespace Torus.Projection.Box.Copies
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {g:κ→Finset ι} {S T:Finset κ} {V W:Finset ι} {i j l:κ}

open Energy
variable [Fintype ι]

theorem separated (hr:0<r) (N:0<m) (co:(r*s).Coprime (m*n)) (H:Cap (r*m) (s*n) f)
    (J:m*tau r s≤Fintype.card ι+d) (K:2+d<tau r s):
    Columnar m f univ (shade r s f):=by
  let _:NeZero m:=⟨N.ne'⟩
  have B:Bound m (tau r s) f univ:=ofAtMost (projectionBound hr co H)
  intro t c x X y Y E
  let g:=fun w=>t*w+c
  have R:=lower_bound (d:=d) (V:=univ) (f:=f) (k:=tau r s) N g
    (by simpa using J) (fun u=>by simp only [g,add_assoc];exact B t (c+u))
  by_contra D
  have A:({x,y}:Finset ι).card<(pick m g f univ).card:=card_le_two.trans_lt (by omega)
  obtain ⟨z,Z,U⟩:=exists_mem_notMem_of_card_lt_card A
  simp only [mem_insert,mem_singleton,not_or] at U
  have L {i:ι} (I:i∈pick m g f univ):
      (f i).1-(f x).1 ≡ ((f i).2-(f x).2)*t [ZMOD m]:=by
    have V:=((mem_filter.mp I).2).sub (mem_filter.mp X).2
    simpa only [g,add_sub_add_right_eq_sub,←sub_mul,mul_comm t] using V
  apply H _ _ _ D (Ne.symm U.1) (Ne.symm U.2)
  exact (Torus.split co _ _ _).mpr ⟨shade_line.mp (dup (Or.inl E)),
    ⟨(f y).2-(f x).2,(f z).2-(f x).2,t,1,L Y,by simp,L Z,by simp⟩⟩

theorem limit (A:Columnar m f univ (shade r s f)) (c:Point):
    Bound m 1 f (fibre r s f c):=by
  intro t b
  apply card_le_one.mpr
  intro x X y Y
  obtain ⟨I,U⟩:=mem_filter.mp X
  obtain ⟨J,V⟩:=mem_filter.mp Y
  exact A t b (mem_filter.mpr ⟨mem_univ _,U⟩) (mem_filter.mpr ⟨mem_univ _,V⟩)
    ((mem_fibre.mp I).trans (mem_fibre.mp J).symm)

theorem at_most (N:0<m) (A:Columnar m f univ (shade r s f)) (c:Point):
    (fibre r s f c).card≤m:=by
  let _:NeZero m:=⟨N.ne'⟩
  rw [←translate_sum (m:=m) f _ (fun _=>0)]
  apply le_trans (sum_le_sum (fun b _=>show
    (pick m (fun _=>0+(b.val:ℤ)) f (fibre r s f c)).card≤1 from
      by simpa using limit A c 0 (b.val:ℤ)))
  simp [ZMod.card]

#print axioms separated
#print axioms at_most

end Torus.Projection.Box.Copies
