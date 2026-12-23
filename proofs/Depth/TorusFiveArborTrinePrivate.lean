import TorusFiveArborTrineCost
namespace Torus.Pencil.Arbor.Depth.Trine
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
variable {C I J K L:ZMod 3}

variable {w:F→F→ℕ} {s:F→ℕ}

def Apart (w:F→F→ℕ) (q:ℕ):Prop:=∀i l:F,l≠i→∀A:F,q<w i A→w l A=0

theorem private_value (S:∀i:F,s i=∑A:F,w i A) (V:Finset (ZMod 3))
    (O:∀A:F,A∉V→w i A=0) (M:V.card*q<s i):
    ∃A:F,q<w i A:=by
  by_contra! R
  apply M.not_ge
  rw [S,←sum_subset (subset_univ V) (fun u _ U=>O u U)]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=V) (fun u _=>R u)

theorem private_all (P:Apart w q) (S:∀i:F,s i=∑A:F,w i A)
    (I₁:3*q<s i) (L:l≠i) (L₁:2*q<s l) (M:∀k:F,q<s k):
    ∀k:F,∃A:F,q<w k A:=by
  obtain ⟨A,U⟩:=private_value S univ (i:=i) (q:=q) (by simp) (by rwa [card_univ,ZMod.card])
  have K:∀u:F,u∉univ.erase A→w l u=0:=by
    intro u V
    have :=show u=A by simpa using V
    subst u
    exact P i l L A U
  obtain ⟨B,W⟩:=private_value S (univ.erase A) K (q:=q)
    (by simpa [card_erase_of_mem,ZMod.card] using L₁)
  have N:B≠A:=by rintro rfl;have :=P i l L B U;omega
  intro k
  by_cases X:k=i
  · subst k;exact ⟨A,U⟩
  by_cases Y:k=l
  · subst k;exact ⟨B,W⟩
  apply private_value S ((univ.erase A).erase B)
  · intro u V
    rcases (show u=B ∨ u=A by
      by_cases W:u=B
      · exact .inl W
      exact .inr (by simpa [W] using V)) with rfl|rfl
    · exact P l k Y _ W
    exact P i k X _ U
  simpa [card_erase_of_mem, N,ZMod.card] using M k

theorem Apart.fixed (P:Apart w q) (E:∀k:F,∃A:F,q<w k A)
    (U:0<w i A) (V:0<w i B):A=B:=by
  choose h K using E
  have move (l i:F) (Y:0<w i (h l)):l=i:=by
    by_contra C
    exact Y.ne' (P l i (Ne.symm C) _ (K l))
  have J:Function.Injective h:=by
    intro j k G
    apply move j k
    rw [G]
    exact lt_of_le_of_lt (Nat.zero_le _) (K k)
  have unique (A:F) (T:0<w i A):A=h i:=by
    obtain ⟨l,rfl⟩:=(Finite.injective_iff_surjective.mp J) A
    exact congrArg h (move l i T)
  exact (unique _ U).trans (unique _ V).symm
end Torus.Pencil.Arbor.Depth.Trine
