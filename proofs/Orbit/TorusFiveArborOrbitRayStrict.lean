import TorusFiveArborOrbitRaySpare
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}


theorem Split.rich_pair (D:Split U f w z c):z∈rich U w 2:=by
  obtain ⟨i,X,j,Y,A,_⟩:=D
  exact mem_rich.mpr (one_lt_card.mpr ⟨i,X,j,Y,A⟩)

theorem Board.strict (h:Board b U f w) (Y:i∈U) (M:i∉heavy U w):
    3*(rich U w 2).card < 10*3^b:=by
  induction b generalizing U f with
  | zero=>have:=h.leaf;rw [pow_zero];omega
  | succ b ih=>
    have H:w i∉rich U w 2:=fun J=>M (mem_filter.mpr ⟨Y,J⟩)
    by_cases D:Solid U f w
    · let V (c:F):=part U (top f) c
      have L:V (top f i)⊆U:=fun _ J=>(mem_part.mp J).1
      have T:i∉heavy (V (top f i)) w:=by
        intro J
        exact H (mem_rich.mpr ((mem_rich.mp (mem_filter.mp J).2).trans
          (card_le_card (filter_subset_filter _ L))))
      have S:=sum_lt_sum (s:=univ) (f:=fun c=>3*(rich (V c) w 2).card)
        (g:=fun _=>10*3^b) (fun c _=>by
           have R:=(h.down c).packing
           unfold V;omega) ⟨top f i,mem_univ _,ih (h.down _) (mem_part.mpr ⟨Y,rfl⟩) T⟩
      rw [←mul_sum,sum_const,card_univ,ZMod.card,smul_eq_mul] at S
      have A:=D.share (k:=2) (by decide)
      unfold V at S
      rw [pow_succ]
      omega
    have B:=h.packing
    by_cases N:(rich U w 3).Nonempty
    · have:=card_pos.mpr N;omega
    have Z (z:Fin t):(fibre U w z).card≤2:=by
      by_contra! L
      exact N ⟨z,mem_rich.mpr L⟩
    have A:3≤3^(b+1):=Nat.le_self_pow (by omega) _
    obtain ⟨z,P|P⟩:=h.one_split D
    · obtain ⟨S,Q,L⟩:=h.avoid P
      have J:=h.spare z S univ L (by intros;exact mem_univ _) Y M
        (fun E=>H (E.symm ▸ P.rich_pair)) (Z z)
      rw [Q,card_univ,ZMod.card] at J
      omega
    obtain ⟨S,Q,L⟩:=h.avoid P
    have J:=h.spare z univ S (by intros;exact mem_univ _) L Y M
      (fun E=>H (E.symm ▸ P.rich_pair)) (Z z)
    rw [Q,card_univ,ZMod.card] at J
    omega

end Torus.Near.Trit
