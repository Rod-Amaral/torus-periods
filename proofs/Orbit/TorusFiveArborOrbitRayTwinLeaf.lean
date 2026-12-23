import TorusFiveArborOrbitRayTwinPairs
namespace Torus.Near.Trit.Twin
open Digits Duplex Finset Ovals
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z N:ℕ} {I J:Type}
local notation "F" => ZMod 3


theorem three (G:v≤3):Panel 0 v (4*v):=by
  obtain ⟨e⟩:Nonempty (Partial.Pre 0 1 0):=by
    apply Function.Embedding.nonempty_of_card_le
    simp
  obtain ⟨g⟩:Nonempty (Partial.Slot v 1):=by
    apply Function.Embedding.nonempty_of_card_le
    simpa using G
  apply sides (fun i:Fin v×Fin 2=>Partial.ink e g (.inr i))
  · intro i j E C
    have Q:(Partial.row i.2).val ≡ (Partial.row j.2).val [MOD 3]:=by
      have W:=(ZMod.intCast_eq_intCast_iff _ _ 3).mp C
      exact Int.natCast_modEq_iff.mp W
    exact Prod.ext E (Fin.ext (Q.eq_of_lt_of_lt (Partial.row i.2).isLt (Partial.row j.2).isLt))
  intro i j l A B C E L
  exact Partial.avoid (flat L) (fun h=>A (Sum.inr.inj h)) (fun h=>B (Sum.inr.inj h))
    (fun h=>C (Sum.inr.inj h)) (congrArg Sum.inr E)

theorem index_ne {i j:Cell} (D:i.2≠j.2):
    ((east (b:=0) 0 i).1:F)≠((east (b:=0) 0 j).1:F):=by
  intro H
  have E:i.2.val≡j.2.val [MOD 3]:=Int.natCast_modEq_iff.mp
    ((ZMod.intCast_eq_intCast_iff _ _ 3).mp H)
  exact D (Fin.ext (E.eq_of_lt_of_lt i.2.isLt j.2.isLt))

theorem full : Panel 0 1 6:=by
  refine panel (I:=Cell) (f:=east (b:=0) 0) (s:=Prod.fst) (e:=fun i=>bit i.2)
    (w:=fun _:Cell=>(0:Fin 1)) ?_ (by decide) (by simp)
  have V (i j k:Cell) (G:May Prod.fst (fun h=>bit h.2) (fun _:Cell=>(0:Fin 1)) i j k):test i j k:=
    fun L K=>(Prod.mk.inj (G L (Prod.ext rfl K))).2
  constructor
  · intro i j A _ E
    have H:i.2=j.2:=by by_contra K; exact index_ne K E
    exact ⟨fun T=>A (Prod.ext T H),congrArg bit H⟩
  intro i j k X Y Z D A B C
  refine ⟨?_,fun L=>tiny i j k X Y Z (V i j k A) (V j k i B) (V k i j C) (high (flat L))⟩
  by_cases E:i.2=j.2
  · refine Or.inr ⟨rfl,index_ne ?_⟩
    intro W
    have K:i.1≠j.1:=fun h=>X (Prod.ext h E)
    have U:i.1≠k.1:=fun h=>Y (Prod.ext h (E.trans W))
    have R:j.1≠k.1:=fun h=>Z (Prod.ext h W)
    omega
  exact Or.inl (index_ne E)

end Torus.Near.Trit.Twin
