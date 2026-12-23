import TorusFiveArborOrbitRayPaint
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

variable [Fintype I] {d:(ZMod 3)→F} {g:(ZMod 3)→Fin t}

theorem pair_planar (H:Rainbow 3 3 f w) (D:x≠y):
    (fibre univ w x).card+(fibre univ w y).card≤4:=by
  let V:=fibre univ w x ∪ fibre univ w y
  have K:Disjoint (fibre univ w x) (fibre univ w y):=by
    apply disjoint_left.mpr
    intro i A B
    exact D ((mem_fibre.mp A).2.symm.trans (mem_fibre.mp B).2)
  rw [←card_union_of_disjoint K]
  let e:Fin V.card ≃ ↥V:=(equivFin V).symm
  let g (i:Fin V.card):I:=(e i).val
  have J:Function.Injective g:=fun _ _ H=>e.injective (Subtype.ext H)
  have R (i:Fin V.card):w (g i)=x ∨ w (g i)=y:=by
    have :=(e i).property
    change g i∈fibre univ w x ∪ fibre univ w y at this
    simpa [mem_fibre] using this
  have big:V.card≤tau 3 3:=by
    refine le_tau (by decide:0<3) ⟨fun i=>f (g i),?_⟩
    intro i j k ij ik jk L
    have E:=H _ _ _ (J.ne ij) (J.ne ik) (J.ne jk) L
    have :=R i
    have :=R j
    have :=R k
    grind
  exact big.trans (plane_upper 3 Nat.prime_three (by decide))

theorem plane_alts (H:Rainbow 3 3 f w) (T:2≤t):
    Fintype.card I≤t+2 ∨
    Fintype.card I≤2*t ∧ Fintype.card I≤t+(rich univ w 2).card:=by
  let r (z:Fin t):=(fibre univ w z).card
  have Y:(∑z,r z)=Fintype.card I:=by
    unfold r fibre
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (by simp),card_univ]
  by_cases E:∀z,r z≤2
  · right
    have L:=sum_le_card_nsmul univ r 2 (fun z _=>E z)
    rw [Y,card_univ,Fintype.card_fin,smul_eq_mul] at L
    refine ⟨by omega,?_⟩
    have B (z:Fin t) (_:z∈univ):r z≤1+(if z∈rich univ w 2 then 1 else 0):=by
      have:=E z
      simp only [mem_rich]
      unfold r at *
      split_ifs <;>omega
    have C:=sum_le_sum B
    rw [Y] at C
    simpa [sum_add_distrib] using C
  push Not at E
  obtain ⟨x,X⟩:=E
  left
  have K (z:Fin t) (Z:z∈univ.erase x):r z≤4-r x:=by
    have W:r z+r x≤4:=pair_planar H (mem_erase.mp Z).1
    omega
  have D:=sum_le_card_nsmul (univ.erase x) r (4-r x) K
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul] at D
  have N:=add_sum_erase univ r (mem_univ x)
  rw [Y] at N
  have J (z:Fin t) (Z:z≠x):r z+r x≤4:=pair_planar H Z
  obtain ⟨z,Z⟩:=card_pos.mp (show 0<(univ.erase x).card by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega)
  have :=J z (mem_erase.mp Z).1
  have J₁:r x≤4:=by omega
  have V:(univ.erase x).sum r≤(t-1)*(4-r x):=D
  change r x+(univ.erase x).sum r=Fintype.card I at N
  rcases (show r x=3 ∨ r x=4 by omega) with R|R
  · rw [show 4-r x=1 by omega,Nat.mul_one] at V
    omega
  rw [show 4-r x=0 by omega,Nat.mul_zero] at V
  omega

end Torus.Near.Trit
