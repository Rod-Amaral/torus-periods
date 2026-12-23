import TorusFiveArborMosaicFive
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t h:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P Q:ZMod (3^b)} {s:ZMod (2^a)} {c:ZMod 3}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem Board.plotLarge (F:Board 3 a (b+1) t) (xy:x≠y)
    (m:2≤(F.rowsAt x P).card) (n:3≤(F.rowsAt y P).card):
    4*(F.rowsAt x P).card≤(F.plots x P).card+(F.plots y P).card:=by
  by_cases Z:∀i∈F.rowsAt x P,¬F.Moves i x b
  · exact (F.solid_sum xy m n Z).trans (Nat.add_le_add (F.plotPool x P) (F.plotPool y P))
  push Not at Z
  obtain ⟨i,H,M⟩:=Z
  have:=F.many_eight xy m n H M
  omega

theorem Board.plotRate (F:Board 3 a (b+1) t) (xy:x≠y) (P:ZMod (3^b)):
    4*((F.rowsAt x P).card+(F.rowsAt y P).card)≤12+((F.plots x P).card+(F.plots y P).card):=by
  have X:=F.rows_small x P
  have Y:=F.rows_small y P
  have:=F.plotBase xy P
  have:=F.plotBase xy.symm P
  by_cases N:(F.rowsAt x P).card+(F.rowsAt y P).card≤4
  · omega
  by_cases K:3≤(F.rowsAt y P).card
  · have:=F.plotLarge xy (by omega) K
    omega
  have:=F.plotLarge (P:=P) xy.symm (by omega) (by omega)
  omega

theorem Board.mosaic (F:Board 3 a (b+1) t):4*t≤2^a+2*3^(b+1):=by
  have R:=sum_le_sum (s:=univ) (fun P _=>F.plotRate (by decide:(0:ZMod 2)≠1) P)
  rw [←mul_sum,sum_add_distrib,F.rows_total,F.rows_total,sum_add_distrib,sum_const,card_univ,
    ZMod.card,smul_eq_mul,sum_add_distrib] at R
  have:=F.plots_total (by decide:(0:ZMod 2)≠1)
  have:=F.plots_total (by decide:(1:ZMod 2)≠0)
  rw [pow_succ]
  omega

theorem Board.mosaic_all {a b t:ℕ} (F:Board 3 a b t) (large:2≤t):4*t≤2^a+2*3^b:=by
  cases b with
  | zero=>
    have H:=Fintype.card_le_of_injective _ (F.col_inj (by decide) 0 0)
    rw [Fintype.card_fin,ZMod.card,pow_zero] at H
    omega
  | succ b=>exact F.mosaic

#print axioms Board.mosaic_all

end
end Torus.Duplex.Ridge
