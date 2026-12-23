import TorusFiveArborPanelRows
namespace Torus.Chain.Panel
open Finset Torus.Tree Torus.Pencil Torus.Square
open scoped Classical
variable {p n t d : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i j k x y w r a b c : ZMod p}

variable {f g : ZMod p → ZMod p} {S T:Finset (ZMod p)}
variable {M:ZMod p→Finset (ZMod p)}


structure Bundle (t:ℕ) (z:ℕ→ℤ) (a:ZMod p) (g:ZMod p→ZMod p)
    (M:ZMod p→Finset (ZMod p)) : Prop where
  first : ∀ i, ∀ x∈M i, face t z i x = a
  next : ∀ i, ∀ x∈M i, face (t+1) z i x = g i

variable (G:Window p n t z) (P:Bundle t z a g M)
include G P

theorem shared (X:x∈M i) (Y:y∈M j) : Same (t+1) z i x j y :=
  (G.common _ _ _ _).succ ((P.first j y Y).trans (P.first i x X).symm)

theorem sameRow (i:ZMod p) :
    Band (t+1) z i (M i) (face (t+2) z i) ∧ Set.InjOn (face (t+2) z i) ↑(M i) :=
  G.split i fun x X y Y=>(shared G P X Y).succ ((P.next i y Y).trans (P.next i x X).symm)

theorem separateRow (J:j≠i) (X:x∈M i) (Y:y∈M j) : g j ≠ g i := by
  rw [←P.next i x X,←P.next j y Y]
  exact separated G.short J (shared G P X Y)

theorem occupy (J:j≠i) (X:x∈M i) (Y:y∈M j) (Q:slope g i j=r) :
    Hits (t+1) (entry z j y-entry z i x) (r*(j-i)) := by
  apply (shared G P X Y).along
  rw [P.next _ _ X,P.next _ _ Y]
  exact (div_eq_iff (sub_ne_zero.mpr J)).mp Q

theorem charge (J:j≠i) (X:x∈M i) (Q:slope g i j=r) :
    (M j).card ≤ cost (t+1) r z i x j := by
  have E:∑ y∈M j, pay (t+1) r z i x j y=(M j).card:=by
    calc
      _=∑ _y∈M j,1:=sum_congr rfl fun _ Y=>out J (occupy G P J X Y Q)
      _= _:=by simp
  rw [←E]
  exact sum_le_sum_of_subset (subset_univ _)

theorem clash (J:j≠i) (K:k≠i) (N:j≠k) (X:x∈M i) (Y:y∈M j)
    (Q:slope g i j=slope g i k) : (M j).card+(M k).card≤p := by
  have R:slope g i j≠0:=div_ne_zero (sub_ne_zero.mpr (separateRow G P J X Y)) (sub_ne_zero.mpr J)
  exact (add_le_add (charge G P J X rfl) (charge G P K X Q.symm)).trans
    (two G.good R _ _ _ N)

end Torus.Chain.Panel
