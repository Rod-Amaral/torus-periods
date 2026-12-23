import TorusFiveArborFillSign
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}

namespace Triangle
open Polynomial
noncomputable section
variable [Fact p.Prime] {h:ℕ} {S:Finset (ZMod p)} {z:ZMod p}
local notation "F" => ZMod p


def Choice (h:ℕ) (S:Finset F) :=
  S.card=h+2 ∧ (1:F)∈S ∧ (-1:F)∈S ∧
  ∀z:F,z∉S → (z-1)^h=(z+1)^h

theorem choice (H:p=2*h+1) (L:0<h) : ∃S:Finset F, Choice h S :=by
  have P:2<p:=by omega
  have O:=two_ne P
  let D:=((nz p).filter fun r=>r^h=1).erase 1
  let g:=fun r:F=>(1+r)/(1-r)
  have J (r:F) (I:r∈D):r≠1:=(mem_erase.mp I).1
  have E (r:F) (I:r∈D): g r-1=r*(g r+1):=by
    have N:1-r≠0:=sub_ne_zero.mpr (J r I).symm
    dsimp [g]
    field_simp
    ring
  have K:Set.InjOn g D:=by
    intro x X y Y W
    have N:1-x≠0:=sub_ne_zero.mpr (J x X).symm
    have M:1-y≠0:=sub_ne_zero.mpr (J y Y).symm
    have T:=(div_eq_div_iff N M).mp W
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show 2*(x-y)=0 by linear_combination T)).resolve_left O
  let A:=D.image g
  have V:h-1≤A.card:=by
    have M:=many H L
    rw [show A=D.image g from rfl,card_image_of_injOn K]
    unfold D
    rw [card_erase_of_mem (by simp [nz])]
    exact Nat.sub_le_sub_right M 1
  obtain ⟨B,U,C⟩:=exists_subset_card_eq V
  have F₁ (z:F) (Z:z∈B): (z-1)^h=(z+1)^h:=by
    obtain ⟨r,I,rfl⟩:=mem_image.mp (U Z)
    have G:r^h=1:=(mem_filter.mp (mem_erase.mp I).2).2
    rw [E r I,mul_pow,G,one_mul]
  refine ⟨univ \ B,?_,?_,?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,C];omega
  · apply mem_sdiff.mpr
    refine ⟨mem_univ _,fun N=>?_⟩
    have R:=F₁ _ N
    rw [sub_self,zero_pow L.ne',one_add_one_eq_two] at R
    exact pow_ne_zero _ O R.symm
  · apply mem_sdiff.mpr
    refine ⟨mem_univ _,fun N=>?_⟩
    have R:=F₁ _ N
    rw [neg_add_cancel,zero_pow L.ne',show (-1:F)-1= -2 by ring] at R
    exact pow_ne_zero _ (neg_ne_zero.mpr O) R
  intro z Z
  exact F₁ _ (Classical.byContradiction fun K=>Z (mem_sdiff.mpr ⟨mem_univ _,K⟩))

end
end Triangle

end Torus.Projection.Energy.Fill
