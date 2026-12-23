import TorusFiveCrossHigh
namespace Torus.Transversal
open Finset Strips Stack
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} {I:Type} [Fintype I] {f:I→Point} {i j:I}

open TwoRows Mirror.Spin
local notation "T" => ZMod 3
variable {F G H:I→Point} {l:ZMod 3} {v:ZMod (3^k)}


def DenseRow (k:ℕ) (l:T) (F:I→Point) :=
  (∀i:I,low 3 (F i)=l) ∧ Function.Injective (fun i:I=>low (3^(k+2)) (F i))

def basket (F:I→Point) (v:ZMod (3^k)) := univ.filter (fun i=>digit (3^k) 3 (F i)=v)

def heads (F:I→Point) (v:ZMod (3^k)) := (basket F v).image (fun i=>digit 3 (3^(k+1)) (F i))

theorem DenseRow.common (h:DenseRow k l F) (g:DenseRow k l G)
    (hi:i∈basket F v) (hj:j∈basket G v) :
    (F i).2≡(G j).2 [ZMOD (3^(k+1):ℕ)] := by
  have t:=(ZMod.intCast_eq_intCast_iff _ _ _).mp ((h.1 i).trans (g.1 j).symm)
  rw [pow_succ']
  exact (cast_y (by decide:0<3) t).mp ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem DenseRow.count (h:DenseRow k l F) (v:ZMod (3^k)) :
    (heads F v).card=(basket F v).card := by
  apply card_image_of_injOn
  intro i hi j hj e
  apply h.2
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by
    rw [pow_succ 3 (k+1)]
    exact (cast_y (by positivity:0<(3:ℕ)^(k+1)) (h.common h hi hj)).mp e)

theorem DenseRow.le (h:DenseRow k l F) (v:ZMod (3^k)) :
    (basket F v).card≤3 := by
  rw [←h.count]
  simpa only [ZMod.card] using card_le_univ (heads F v)

theorem DenseRow.covers (h:DenseRow k l F) (big:3≤(basket F v).card) (t:T) :
    ∃i∈basket F v,digit 3 (3^(k+1)) (F i)=t := by
  have e:heads F v=univ:=eq_of_subset_of_card_le (subset_univ _)
    (by rw [h.count,card_univ,ZMod.card];exact big)
  exact mem_image.mp (show t∈heads F v by rw [e];exact mem_univ _)

#print axioms DenseRow.covers

end
end Torus.Transversal
