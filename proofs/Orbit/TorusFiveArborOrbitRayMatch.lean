import TorusFiveArborOrbitRayThinBound
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

variable [Fintype I] {d:(ZMod 3)→F} {g:(ZMod 3)→Fin t}

omit [Fintype I] in
theorem match_axis (H:axis b f i=axis b f j) (l:I):
    Line 3 (3^(b+1)) (f i) (f l) (f j):=by
  simp only [axis,Prod.mk.injEq,slope] at H
  obtain ⟨⟨P,Q⟩,Y⟩:=H
  have C:col f i=col f j:=by linear_combination 2*P-Q
  have X:top f i=top f j:=by linear_combination P-Q
  have D: (f i).2 % 3 = (f j).2 % 3:=(ZMod.intCast_eq_intCast_iff _ _ 3).mp X
  have W: (f i).2/3 ≡ (f j).2/3 [ZMOD (3^b:ℕ)]:=(ZMod.intCast_eq_intCast_iff _ _ _).mp Y
  have Z: (f i).1 ≡ (f j).1 [ZMOD (3:ℕ)]:=(ZMod.intCast_eq_intCast_iff _ _ 3).mp C
  have E:=(W.mul_left' (c:=(3:ℤ))).add_left ((f i).2%3)
  rw [Int.emod_add_mul_ediv,D,Int.emod_add_mul_ediv] at E
  refine ⟨1,0,(f l).1-(f i).1,(f l).2-(f i).2,by simp,by simp,?_,?_⟩
  · rw [zero_mul];simpa using Z.symm.sub_right (f i).1
  rw [zero_mul,pow_succ',Nat.cast_mul]
  simpa using E.symm.sub_right (f i).2

theorem heavy_match (H:Rainbow 3 (3^(b+1)) f w) (A:3≤Fintype.card I)
    (X:i∈heavy U w) (B:axis b f i=axis b f j):i=j:=by
  by_contra Y
  obtain ⟨k,K,L⟩:=exists_mem_notMem_of_card_lt_card
    (show ({i}:Finset I).card<(fibre U w (w i)).card by
      rw [card_singleton];exact mem_rich.mp (mem_filter.mp X).2)
  have ik:i≠k:=fun e=>L (mem_singleton.mpr e.symm)
  by_cases J:k=j
  · obtain ⟨r,_,R⟩:=exists_mem_notMem_of_card_lt_card
      (show ({i,j}:Finset I).card<(univ:Finset I).card by rw [card_univ];simp [Y];omega)
    simp only [mem_insert,mem_singleton,not_or] at R
    exact (H i r j (Ne.symm R.1) Y R.2 (match_axis B r)).2.1 (J ▸ (mem_fibre.mp K).2.symm)
  exact (H i k j ik Y J (match_axis B k)).1 (mem_fibre.mp K).2.symm

def cells (u v r:F):Finset (F×F):=univ.filter fun i=>i.1≠u ∧ i.2≠v ∧ 2*i.1-i.2≠r

theorem cell_max:∀u v r:F,(cells u v r).card≤3:=by decide +kernel

end Torus.Near.Trit
