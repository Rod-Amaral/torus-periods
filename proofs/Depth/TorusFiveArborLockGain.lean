import TorusFiveArborLockRoll
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t h:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P Q:ZMod (3^b)} {s:ZMod (2^a)} {c:ZMod 3}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


def Board.cost (F:Board 3 a (b+1) t) (x y:ZMod 2) (P:ZMod (3^b)) (c:ZMod 3):ℕ:=
   ((F.roll c).plots x P).card+((F.roll c).plots y P).card

def Board.gain (F:Board 3 a (b+1) t) (x y:ZMod 2) (P:ZMod (3^b)):ℕ:=
   ∑c:ZMod 3,(F.cost x y P c-(((F.roll c).rowsAt x P).card+((F.roll c).rowsAt y P).card))

theorem Board.gain_comm (F:Board 3 a (b+1) t) (x y:ZMod 2) (P:ZMod (3^b)):
    F.gain x y P=F.gain y x P:=by
  apply sum_congr rfl
  intro c _
  unfold Board.cost
  omega

theorem Board.gain_all (F:Board 3 a (b+1) t) (A:F.Inside i x P) (B:F.Inside j y P)
    (H:∀c,F.cost x y P c≥(F.rowsAt x P).card+(F.rowsAt y P).card+n):
    3*n≤F.gain x y P:=by
  have E (c:ZMod 3) (_:c∈univ):n≤F.cost x y P c-
      (((F.roll c).rowsAt x P).card+((F.roll c).rowsAt y P).card):=by
    rw [F.rollRows c A,F.rollRows c B]
    have:=H c
    omega
  simpa only [Board.gain,sum_const,card_univ,ZMod.card,smul_eq_mul] using sum_le_sum E

theorem Board.gain_once (F:Board 3 a (b+1) t) (A:F.Inside i x P) (B:F.Inside j y P)
    (H:F.cost x y P c≥(F.rowsAt x P).card+(F.rowsAt y P).card+n):
    n≤F.gain x y P:=by
  unfold Board.gain
  refine le_trans ?_ (single_le_sum (f:=fun z=>F.cost x y P z-
      (((F.roll z).rowsAt x P).card+((F.roll z).rowsAt y P).card))
      (fun z _=>Nat.zero_le _) (mem_univ c))
  rw [F.rollRows c A,F.rollRows c B]
  omega

theorem Board.total_gain (F:Board 3 a (b+1) t) (xy:x≠y):
    (∑P,F.gain x y P)+6*t≤6*2^a:=by
  have E (c:ZMod 3) (_:c∈univ):
      (∑P,(F.cost x y P c-(((F.roll c).rowsAt x P).card+((F.roll c).rowsAt y P).card)))+2*t≤2*2^a:=by
    have H (P:ZMod (3^b)):
        (F.cost x y P c-(((F.roll c).rowsAt x P).card+((F.roll c).rowsAt y P).card))+
        (((F.roll c).rowsAt x P).card+((F.roll c).rowsAt y P).card)=F.cost x y P c:=
      Nat.sub_add_cancel (Nat.add_le_add ((F.roll c).plotBase xy P) ((F.roll c).plotBase xy.symm P))
    have R:=sum_congr (s₁:=univ) rfl (fun P _=>H P)
    rw [sum_add_distrib,sum_add_distrib (f:=fun P=>((F.roll c).rowsAt x P).card),
      Board.rows_total,Board.rows_total] at R
    unfold Board.cost at *
    rw [sum_add_distrib (f:=fun P=>((F.roll c).plots x P).card)] at R
    have:= (F.roll c).plots_total xy
    have:= (F.roll c).plots_total xy.symm
    omega
  have W:=sum_le_sum E
  rw [sum_add_distrib,sum_const,sum_const,card_univ,ZMod.card,smul_eq_mul,smul_eq_mul] at W
  unfold Board.gain
  rw [sum_comm]
  omega

end
end Torus.Duplex.Ridge
