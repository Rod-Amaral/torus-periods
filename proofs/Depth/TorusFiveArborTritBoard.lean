import TorusFiveArborRatioBound
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3

def fibre (U:Finset I) (w:I→Fin t) (z:Fin t):=U.filter fun i=>w i=z
def rich (U:Finset I) (w:I→Fin t) (k:ℕ):=univ.filter fun z=>k≤(fibre U w z).card
def col (f:I→Point) (i:I):F:=(f i).1
def top (f:I→Point) (i:I):F:=(f i).2

theorem mem_fibre {i:I} {z:Fin t}:i∈fibre U w z ↔ i∈U ∧ w i=z:=mem_filter
theorem mem_rich {z:Fin t}:z∈rich U w k ↔ k≤(fibre U w z).card:=by
  simp [rich]

structure Board (b:ℕ) (U:Finset I) (f:I→Point) (w:I→Fin t) : Prop where
  sep:∀i∈U,∀j∈U,w i=w j → col f i=col f j → i=j
  safe:∀i∈U,∀j∈U,∀l∈U,i≠j → i≠l → j≠l → w i=w j → ¬Line 3 (3^(b+1)) (f i) (f j) (f l)

variable {z y:Fin t}

theorem Board.inj (h:Board b U f w) (z:Fin t):
    Set.InjOn (col f) (fibre U w z:Set I):=by
  intro i hi j hj
  exact h.sep i (mem_fibre.mp hi).1 j (mem_fibre.mp hj).1
    ((mem_fibre.mp hi).2.trans (mem_fibre.mp hj).2.symm)

theorem Board.max (h:Board b U f w) (z:Fin t):(fibre U w z).card≤3:=by
  rw [←card_image_of_injOn (h.inj z)]
  simpa using card_le_univ ((fibre U w z).image (col f))

theorem Board.spans (h:Board b U f w) (Z:z∈rich U w 3) (x:F):
    ∃i∈fibre U w z,col f i=x:=by
  have E: (fibre U w z).image (col f)=univ:=by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn (h.inj z),card_univ,ZMod.card]
    exact mem_rich.mp Z
  exact mem_image.mp (show x∈(fibre U w z).image (col f) from E.symm ▸ mem_univ x)

theorem Board.count (h:Board b U f w):
    U.card≤t+(rich U w 2).card+(rich U w 3).card:=by
  have E(z:Fin t) (_:z∈univ) : (fibre U w z).card ≤
      1+(if z∈rich U w 2 then 1 else 0)+(if z∈rich U w 3 then 1 else 0):=by
    have := h.max z
    simp only [mem_rich]
    split_ifs <;> omega
  have D:=sum_le_sum E
  have C:(∑z,(fibre U w z).card)=U.card:=by
    unfold fibre
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  simpa [sum_add_distrib,C] using D

theorem pairs_le (U:Finset I) (w:I→Fin t):(rich U w 2).card≤t:=by
  simpa using card_le_univ (rich U w 2)

theorem two_points (Y:y∈rich U w 2) :
    ∃i∈fibre U w y, ∃j∈fibre U w y,i≠j:=
  one_lt_card.mp (mem_rich.mp Y)
end Torus.Near.Trit
