import TorusFiveArborDuetJoin
namespace Torus.Pencil.Arbor.Depth.Duet
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

noncomputable def low (m t D:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F) :ℕ:=
  ((range (3^m)).filter fun x=>f x=A ∧ ¬DeepAt 3 (t+1) m D z x).card

noncomputable def high (m t D:ℕ) (z:ℕ→ℤ):ℕ:=
  ((range (3^m)).filter (DeepAt 3 (t+1) m D z)).card

theorem low_bound:low m t D z f A ≤ groupSize 3 m f A:=by
  apply card_le_card
  intro x X
  exact mem_filter.mpr ⟨(mem_filter.mp X).1,(mem_filter.mp X).2.1⟩

theorem low_plus: groupSize 3 m f A≤low m t D z f A+high m t D z:=by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x X
  obtain ⟨K,C⟩:=mem_filter.mp X
  by_cases W:DeepAt 3 (t+1) m D z x
  · exact mem_union_right _ (mem_filter.mpr ⟨K,W⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨K,C,W⟩)

theorem low_sum (L:Lip 3 z):
    low (m+1) (t+1) D z f A=∑i:F,low m t D (child z i) (f ∘ put i) A:=by
  unfold low
  simp only [card_filter]
  rw [sum_digits]
  simp only [at_child L,Function.comp_apply]

theorem high_sum (L:Lip 3 z):
    high (m+1) (t+1) D z=∑i:F,high m t D (child z i):=by
  unfold high
  simp only [card_filter]
  rw [sum_digits]
  simp only [at_child L]

theorem low_pick (L:Lip 3 z) (W:12*q<low (m+1) (t+1) D z f A):
    ∃i:F,4*q<low m t D (child z i) (f ∘ put i) A:=by
  by_contra! R
  rw [low_sum L] at W
  have P:=sum_le_sum (s:=univ) (fun i _=>R i)
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul] at P
  omega

theorem group_le:groupSize 3 m f A≤3^m:=(Nat.le_add_right _ _).trans_eq (away_sum 3 m f A)

theorem Small.beyond (U:Small (a+1) d q z f A) (E:Barren 3 D (t+1) (a+1) (n+1) z)
    (O:OpenLevels 3 (a+1) (t+1) D z f A) (J:t+1<d) (W:d<D)
    (big:4*q<groupSize 3 (a+1) (f ∘ put i) A):Beyond 3 (a+1) f i A:=by
  by_contra R
  unfold Beyond at R
  push Not at R
  have L:i+1≠i:=by simp
  have V:Solid 3 (a+1) (f ∘ put (i+1)) A:=R _ L
  have X:=big.trans_le group_le
  have K:=U.pass E.good.lip L.symm (show 4*q<groupSize 3 (a+1) (f ∘ put (i+1)) A by
    rwa [solidTotal V]) (by omega)
  rw [pow_succ'] at X
  exact K.solid (E.down _) W (fun j Y Z=>(O j (by omega) Z).down E.good.lip _) V (by omega)
end Torus.Pencil.Arbor.Depth.Duet
