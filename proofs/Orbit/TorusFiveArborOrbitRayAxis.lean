import TorusFiveArborTritExact
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

theorem Board.exclusive (h:Board b U f w) (A:i∈heavy U w) (B:j∈U)
    (X:col f i=col f j)
    (Y:(f i).2≡(f j).2 [ZMOD (3^(b+1):ℕ)]): i=j:=by
  by_contra D
  obtain ⟨C,E⟩:=mem_filter.mp A
  have I₁:i∈fibre U w (w i):=mem_fibre.mpr ⟨C,rfl⟩
  obtain ⟨k,K,L⟩:=exists_mem_notMem_of_card_lt_card
    (show ({i}:Finset I).card<(fibre U w (w i)).card by rw [card_singleton];exact mem_rich.mp E)
  have ik:i≠k:=fun e=>L (mem_singleton.mpr e.symm)
  have kj:k≠j:=fun M=>ik (h.inj (w i) I₁ K (by rw [M];exact X))
  apply h.safe i C k (mem_fibre.mp K).1 j B ik D kj (mem_fibre.mp K).2.symm
  have Q: (f i).1 ≡ (f j).1 [ZMOD (3:ℕ)]:=(ZMod.intCast_eq_intCast_iff _ _ 3).mp X
  refine ⟨1,0,(f k).1-(f i).1,(f k).2-(f i).2,by simp,by simp,?_,?_⟩
  · rw [zero_mul];simpa using Q.symm.sub_right (f i).1
  rw [zero_mul];simpa using Y.symm.sub_right (f i).2

def axis (b:ℕ) (f:I→Point) (i:I) : (F×F)×ZMod (3^b):=
  ((slope f 1 i,slope f 2 i),(((f i).2/3:ℤ):ZMod (3^b)))

theorem Board.axis_injective (h:Board b U f w):
    Set.InjOn (axis b f) (heavy U w:Set I):=by
  intro i A j B K
  simp only [axis,Prod.mk.injEq,slope] at K
  obtain ⟨⟨P,Q⟩,Y⟩:=K
  apply h.exclusive A (mem_filter.mp B).1
  · linear_combination 2*P-Q
  have X:top f i=top f j:=by linear_combination P-Q
  have D: (f i).2 % 3 = (f j).2 % 3:=(ZMod.intCast_eq_intCast_iff _ _ 3).mp X
  have W: (f i).2/3 ≡ (f j).2/3 [ZMOD (3^b:ℕ)]:=(ZMod.intCast_eq_intCast_iff _ _ _).mp Y
  rw [pow_succ',Nat.cast_mul]
  have E:=(W.mul_left' (c:=(3:ℤ))).add_left ((f i).2%3)
  rw [Int.emod_add_mul_ediv,D,Int.emod_add_mul_ediv] at E
  exact E

end Torus.Near.Trit
