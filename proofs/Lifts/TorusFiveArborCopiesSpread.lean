import TorusFiveArborCopiesLimit
namespace Torus.Projection.Box.Copies
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {g:κ→Finset ι} {S T:Finset κ} {V W:Finset ι} {i j l:κ}

open Energy
variable [Fintype ι]

theorem sheet_iff (N:0<m) (A:Columnar m f univ (shade r s f)) (c:Point):
    c∈copies r s m f ↔ Sheet m f (fibre r s f c):=by
  constructor
  · intro X
    have U:=(mem_filter.mp X).2
    have E:=limit A c
    apply (all_choices N).mp
    intro t b
    apply le_antisymm (E _ _)
    have R:=lower_bound (k:=1) (d:=0) (V:=fibre r s f c) (f:=f) N (fun y=>t*y+b)
      (by rw [U];omega) (fun u=>by simp only [add_assoc];exact E t (b+u))
    simpa using R
  intro T
  have B:=T.count N
  obtain ⟨i,I⟩:=card_pos.mp (B.symm ▸ N:0<(fibre r s f c).card)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,mem_fibre.mp I⟩,B⟩

theorem count_bound (N:0<m) (A:Columnar m f univ (shade r s f)):
    Fintype.card ι≤(support r s f).card*(m-1)+(copies r s m f).card:=by
  have E:Fintype.card ι=∑ c∈support r s f,(fibre r s f c).card:=by
    rw [←card_univ]
    exact card_eq_sum_card_fiberwise (s:=univ) (t:=support r s f) (f:=shade r s f)
      (fun i I=>mem_image_of_mem _ I)
  rw [E,copies,card_filter]
  rw [←smul_eq_mul,←sum_const,←sum_add_distrib]
  apply sum_le_sum
  intro c _
  have B:=at_most N A c
  split <;>omega

theorem spread (hr:0<r) (ha:0<a) (co:(r*s).Coprime p)
    (H:Cap (r*p^a) (s*p^b) f) (J:p^a*tau r s≤Fintype.card ι+d) (K:2+d<tau r s):
    Fintype.card ι≤(support r s f).card*(p^a-1)+p^(b+1-heightIndex p a):=by
  have N:=Nat.pow_pos (prime p).pos (n:=a)
  have A:=separated hr N ((co.pow_right a).mul_right (co.pow_right b)) H J K
  exact (count_bound N A).trans (Nat.add_le_add_left (common_bound ha co H) _)

#print axioms sheet_iff
#print axioms spread

end Torus.Projection.Box.Copies
