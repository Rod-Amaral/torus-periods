import TorusFiveArborTritAgree
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

def level (f:I→Point) (c:F) (i:I):F:=top f i-c*col f i

def heavy (U:Finset I) (w:I→Fin t):=U.filter fun i=>w i∈rich U w 2

theorem across (E:level f c i=level f c j) (G:level f c i=level f c l) :
    Line 3 (3^(0+1)) (f i) (f j) (f l):=by
  apply (plane_det Nat.prime_three _ _ _).mpr
  change (col f j-col f i)*(top f l-top f i)-(top f j-top f i)*(col f l-col f i)=0
  unfold level at E G
  linear_combination (col f l-col f i)*E-(col f j-col f i)*G

theorem Board.meet (h:Board b U f w) (A:i∈fibre U w z) (B:j∈fibre U w z)
    (ij:i≠j):∃c:F,level f c i=level f c j:=by
  have E:col f i≠col f j:=fun G=>ij (h.inj z A B G)
  let c:=(top f i-top f j)/(col f i-col f j)
  have L:c*(col f i-col f j)=top f i-top f j:=div_mul_cancel₀ _ (sub_ne_zero.mpr E)
  refine ⟨c,?_⟩
  unfold level
  linear_combination -L

theorem Board.distinct (h:Board 0 U f w) (A:i∈heavy U w) (B:j∈U)
    (X:col f i=col f j) (Y:top f i=top f j) : i=j:=by
  by_contra D
  obtain ⟨C,E⟩:=mem_filter.mp A
  have I₁:i∈fibre U w (w i):=mem_fibre.mpr ⟨C,rfl⟩
  obtain ⟨k,K,L⟩:=exists_mem_notMem_of_card_lt_card
    (show ({i}:Finset I).card<(fibre U w (w i)).card by rw [card_singleton];exact mem_rich.mp E)
  have ik:i≠k:=fun e=>L (mem_singleton.mpr e.symm)
  obtain ⟨c,T⟩:=h.meet I₁ K ik
  have kj:k≠j:=fun M=>ik (h.inj (w i) I₁ K (by rw [M];exact X))
  apply h.safe i C k (mem_fibre.mp K).1 j B ik D kj (mem_fibre.mp K).2.symm
  exact across T (by simp only [level,X,Y])

theorem Board.line_le (h:Board 0 U f w) (c e:F):
    (part (heavy U w) (level f c) e).card≤3:=by
  let V:=part (heavy U w) (level f c) e
  have K:Set.InjOn (col f) (V:Set I):=by
    intro i A j B X
    obtain ⟨R,Y⟩:=mem_part.mp A
    obtain ⟨S,Z⟩:=mem_part.mp B
    apply h.distinct R (mem_filter.mp S).1 X
    have H:=Y.trans Z.symm
    rw [level,level,X] at H
    exact sub_left_inj.mp H
  change V.card≤3
  rw [←card_image_of_injOn K]
  simpa using card_le_univ (V.image (col f))
end Torus.Near.Trit
