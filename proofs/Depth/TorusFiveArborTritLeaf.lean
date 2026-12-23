import TorusFiveArborTritPairs
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

theorem Board.two_labels (h:Board 0 U f w) (X:x∈rich U w 3) (Y:y∈rich U w 2):x=y:=by
  by_contra D
  let V:=fibre U w x ∪ fibre U w y
  have K:Disjoint (fibre U w x) (fibre U w y):=by
    apply disjoint_left.mpr
    intro i A B
    exact D ((mem_fibre.mp A).2.symm.trans (mem_fibre.mp B).2)
  have size:5≤V.card:=by
    rw [show V=fibre U w x ∪ fibre U w y from rfl,card_union_of_disjoint K]
    exact Nat.add_le_add (mem_rich.mp X) (mem_rich.mp Y)
  let e:Fin V.card ≃ ↥V:=(equivFin V).symm
  let g (i:Fin V.card):I:=(e i).val
  have J:Function.Injective g:=fun _ _ H=>e.injective (Subtype.ext H)
  have R (i:Fin V.card):g i∈U ∧ (w (g i)=x ∨ w (g i)=y):=by
    have :=(e i).property
    change g i∈fibre U w x ∪ fibre U w y at this
    simp only [mem_union,mem_fibre] at this
    tauto
  have big:V.card≤tau 3 3:=by
    refine le_tau (by decide:0<3) ⟨fun i=>f (g i),?_⟩
    intro i j k ij ik jk L
    have H:=Duplex.flat L
    have E:w (g i)=w (g j) ∨ w (g j)=w (g k) ∨ w (g k)=w (g i):=by
      have :=(R i).2
      have :=(R j).2
      have :=(R k).2
      grind
    rcases E with A|A|A
    · exact h.safe _ (R i).1 _ (R j).1 _ (R k).1 (J.ne ij) (J.ne ik) (J.ne jk) A L
    · exact h.safe _ (R j).1 _ (R k).1 _ (R i).1 (J.ne jk) (J.ne ij.symm) (J.ne ik.symm) A H.rotate.line
    exact h.safe _ (R k).1 _ (R i).1 _ (R j).1 (J.ne ik.symm) (J.ne jk.symm) (J.ne ij) A H.rotate.rotate.line
  have :=plane_upper 3 Nat.prime_three (by decide)
  omega

theorem cards (U:Finset I) (w:I→Fin t):(rich U w 3).card≤(rich U w 2).card:=by
  apply card_le_card
  intro z Z
  exact mem_rich.mpr ((show 2≤3 by decide).trans (mem_rich.mp Z))

theorem Board.leaf (h:Board 0 U f w):2*(rich U w 3).card+(rich U w 2).card≤3:=by
  have H:=h.leaf_pairs
  by_cases K:(rich U w 3).Nonempty
  · obtain ⟨x,X⟩:=K
    have C:(rich U w 2).card≤1:=card_le_one.mpr fun _ Y _ Z=>
      (h.two_labels X Y).symm.trans (h.two_labels X Z)
    have :=cards U w
    omega
  rw [not_nonempty_iff_eq_empty.mp K,card_empty]
  omega
end Torus.Near.Trit
