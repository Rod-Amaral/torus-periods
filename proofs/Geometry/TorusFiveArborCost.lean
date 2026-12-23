import TorusFiveArborPay
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

variable {m n t':ℕ} {R:K→ℕ} {F:ℕ→ℕ}
theorem fitsRow.weaken (H:fitsRow M x y m F) (L:m≤t'):fitsRow M x y t' F:=by
  intro i u W
  obtain ⟨A,B,C⟩:=H i u W
  exact ⟨A,B,C.trans L⟩

theorem costFlip (n x y:ℕ):cost4 n x y=cost4 n y x:=by
  unfold cost4
  rw [min_comm,max_comm,add_comm x y]
  split_ifs <;> omega

theorem checkCost (Q:pay4 (arrangementOf R) n)
    (H:∀i:K,extraDeck (R i)≠[] → encode (M i)∈extraDeck (R i))
    (W:fitsRow M x y m id) (X:x≤9) (Y:y≤9): cost4 n x y≤m:=by
  by_contra! L
  have P {i:K} {a:ℕ} (U:R i=a) (V:extraDeck a≠[]):encode (M i)∈extraDeck a:=by
    subst a;exact H i V
  obtain ⟨A,B,C,T⟩:=Q
  obtain ⟨i,U,⟨V,Z⟩|⟨V,Z⟩⟩:=arrangementOf.order R _ rfl
  · have D:=T _ (P U A) _ (P V B) _ (P Z C) ⟨_,Nat.lt_succ_iff.mpr X⟩ ⟨_,Nat.lt_succ_iff.mpr Y⟩
    rw [in_order] at D
    dsimp only at D
    exact D (by omega) ((W.rotate i).weaken (by omega))
  have D:=T _ (P U A) _ (P V B) _ (P Z C) ⟨_,Nat.lt_succ_iff.mpr Y⟩ ⟨_,Nat.lt_succ_iff.mpr X⟩
  rw [reverse_order] at D
  dsimp only at D
  rw [costFlip] at D
  exact D (by omega) ((W.invert i).weaken (by omega))

#print axioms checkCost

end Torus.Pencil.Fuse.Arbor
