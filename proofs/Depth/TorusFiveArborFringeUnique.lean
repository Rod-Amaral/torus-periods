import TorusFiveArborFringeMeet
import TorusFiveArborConcordSparse
import TorusFiveArborBarrierPair
namespace Torus.Pencil.Arbor.Depth.Fringe
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

variable {D K c : ℕ}
open Torus.Pencil.Arbor.Depth.Density

theorem unique (E:Barren p D (b+1) (a+b+1) (n+1) z)
    (T:Tint p (a+1+b+1) (b+1) z f)
    (J:b+1<D) (U₀:OpenLevels p (a+b+1) (b+1) D z f A)
    (X:p*p^(a+1+b)<(p+1)*groupSize p (a+1+b) (f ∘ put i) A)
    (Y:p*p^(a+1+b)≤(p+1)*groupSize p (a+1+b) (f ∘ put l) B):
    A=B:=by
  by_contra N
  have I:l≠i:=by
    rintro rfl
    have U:groupSize p (a+1+b) (f ∘ put l) A+groupSize p (a+1+b) (f ∘ put l) B≤p^(a+1+b):=by
      unfold groupSize
      rw [←card_union_of_disjoint (by
        refine disjoint_left.mpr ?_
        intro u M L
        exact N ((mem_filter.mp M).2.symm.trans (mem_filter.mp L).2))]
      exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (card_range _).le
    have P:=Nat.mul_le_mul_right (p^(a+1+b)) (prime p).one_lt.le
    have Q:=Nat.mul_le_mul_left (p+1) U
    nlinarith only [P,Q,X,Y]
  have V:0<groupSize p (a+1+b) (f ∘ put i) A:=
    Nat.pos_of_ne_zero (fun Z=>by rw [Z,mul_zero] at X;omega)
  have H:=E.good
  rw [show a+b+1+1=a+1+b+1 by omega] at H
  have W:=T.down H.lip i
  have Q:Settled p (a+1+b) (b+1) (f ∘ put i) A:=by
    intro x L y M K C
    exact ((W.diff L M).mpr ((H.restrict i).lip K)).symm.trans C
  have R:=div_ne_zero (sub_ne_zero.mpr (Ne.symm N)) (sub_ne_zero.mpr I)
  have K:=Density.member I (A:=A) (B:=B) (div_mul_cancel₀ _ (sub_ne_zero.mpr I)).symm f (a+1+b)
  apply Density.threshold X Y
  rcases meet E T J U₀ Q R V with L|L <;> omega

end Torus.Pencil.Arbor.Depth.Fringe
