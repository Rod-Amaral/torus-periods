import TorusFiveArborOrbitRayTrim
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

theorem Board.half (h:Board b U f w) (D:¬Solid U f w):
    (rich U w 2).card≤3*3^b+1:=by
  obtain ⟨z,P|P⟩:=h.one_split D
  · obtain ⟨S,A,L⟩:=h.avoid P
    have H:=h.trim z S univ L (by intros;exact mem_univ _)
    rw [A,card_univ,ZMod.card] at H
    omega
  obtain ⟨T,B,R⟩:=h.avoid P
  have H:=h.trim z univ T (by intros;exact mem_univ _) R
  rw [B,card_univ,ZMod.card] at H
  omega

theorem Board.both (h:Board b U f w) (D:¬Solid U f w) (Z:z∈rich U w 3):
    (rich U w 2).card≤2*3^b+1:=by
  obtain ⟨S,A,L⟩:=h.avoid (h.split_of_not Z D (by decide:(1:F)≠0))
  obtain ⟨T,B,R⟩:=h.avoid (h.split_of_not Z D (by decide:(2:F)≠0))
  have H:=h.trim z S T L R
  rw [A,B] at H
  omega

theorem Board.packing (h:Board b U f w):
    7*(rich U w 3).card+3*(rich U w 2).card≤10*3^b:=by
  induction b generalizing U f with
  | zero=>
    have H:=h.leaf
    have K:=cards U w
    omega
  | succ b ih=>
    by_cases D:Solid U f w
    · have C:=sum_le_sum (s:=univ) (fun (c:F) _=>ih (h.down c))
      rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_univ,ZMod.card,smul_eq_mul] at C
      have A:=D.share (k:=2) (by decide)
      have B:=D.share (k:=3) (by decide)
      rw [pow_succ]
      omega
    have U₁:3≤3^(b+1):=by
      have:=Nat.pow_pos (by decide:0<3) (n:=b)
      rw [pow_succ];omega
    by_cases L:3≤(rich U w 2).card
    case neg=>have:=cards U w;omega
    have V:¬2≤(rich U w 3).card:=fun R=>D (h.agree R L)
    by_cases A:(rich U w 3).Nonempty
    · obtain ⟨z,Z⟩:=A
      have:=h.both D Z
      omega
    rw [not_nonempty_iff_eq_empty.mp A,card_empty]
    have:=h.half D
    omega

theorem Board.envelope (h:Board b U f w):
    7*U.card≤11*t+10*3^b:=by
  have:=h.count
  have:=h.packing
  have:=pairs_le U w
  omega

end Torus.Near.Trit
