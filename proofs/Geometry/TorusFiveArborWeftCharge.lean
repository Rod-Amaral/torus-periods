import TorusFiveArborWeftExclude
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

def Board.incoming (F:Board 3 a (b+1) t) (x y:ZMod 2) (P:ZMod (3^b)):ℕ:=
  ((F.rowsAt x P).filter (F.Tag y x)).card
def Board.outgoing (F:Board 3 a (b+1) t) (x y:ZMod 2) (P:ZMod (3^b)):ℕ:=
  ((F.rowsAt x P).filter (F.Tag x y)).card
def Board.billable (F:Board 3 a (b+1) t) (x:ZMod 2) (P:ZMod (3^b)):=
  F.pool x P ∪ (F.rowsAt x P).image (fun i=>F.S (i,x,0))

theorem Board.incoming_le (F:Board 3 a (b+1) t) (x y:ZMod 2) (P:ZMod (3^b)):
    F.incoming x y P≤(F.rowsAt x P).card:=card_filter_le _ _

theorem Board.minusIn (F:Board 3 a (b+1) t) (x y:ZMod 2) (P:ZMod (3^b)):
    F.incoming x y P+((F.rowsAt x P).filter (fun i=>¬F.Tag y x i)).card=(F.rowsAt x P).card:=
  card_filter_add_card_filter_not _

theorem Board.leave_le (F:Board 3 a (b+1) t) (x y:ZMod 2) (P:ZMod (3^b)):
    F.incoming x y P+F.outgoing x y P≤(F.rowsAt x P).card:=by
  rw [←F.minusIn x y P]
  exact Nat.add_le_add_left (card_le_card (fun i h=>mem_filter.mpr
    ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.opposite⟩)) _

theorem Board.baseline (F:Board 3 a (b+1) t) (xy:x≠y) (P:ZMod (3^b)):
    (F.rowsAt x P).card≤(F.billable x P).card:=by
  have E:=card_le_card (s:= (F.rowsAt x P).image (fun i=>F.S (i,x,0)))
    (show _⊆F.billable x P from subset_union_right)
  rwa [card_image_of_injective _ (F.bin_inj xy 0)] at E

theorem Board.poolBill (F:Board 3 a (b+1) t) (x:ZMod 2) (P:ZMod (3^b)):
    (F.pool x P).card≤(F.billable x P).card:=card_le_card subset_union_left

theorem Board.in_total (F:Board 3 a (b+1) t) (x y:ZMod 2):
    ∑P,F.incoming x y P=∑P,F.outgoing y x P:=by
  let V:Finset (Fin t):=univ.filter (F.Tag y x)
  have L (z:ZMod 2):∑P,((F.rowsAt z P).filter (F.Tag y x)).card=V.card:=by
    simp only [Board.rowsAt,filter_filter]
    simpa [V,filter_filter,and_comm] using sum_card_fiberwise_eq_card_filter
     V (univ:Finset (ZMod (3^b))) (fun i=>F.rootAt z i 0)
  exact (L x).trans (L y).symm

#print axioms Board.in_total

end
end Torus.Duplex.Ridge
