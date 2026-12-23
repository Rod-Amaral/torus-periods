import TorusFiveArborSwitchWalk
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {F:Finset (Event ι 2)} {u₁ v₁:ZMod 2} {x₁:ι→ZMod 2}

/-- Solutions differ by independent flips of whole components. -/
theorem flips (H:Flow.Listed F) (X:Avoids F x₁) (y:ι→ZMod 2):
    Avoids F y ↔ ∀i j u,Walk F i j u → y j-x₁ j=y i-x₁ i:=by
  constructor
  · intro Y i j u W
    linear_combination W.sum ((edges H).mp Y).2-W.sum ((edges H).mp X).2
  intro T
  apply (edges H).mpr
  obtain ⟨N,K⟩:=(edges H).mp X
  refine ⟨N,?_⟩
  intro i j u E
  linear_combination T i j u (.link E)+K i j u E

noncomputable abbrev Components (F:Finset (Event ι 2)):=Set.range (root F)

noncomputable def project (F:Finset (Event ι 2)) (i:ι):Components F:=⟨root F i,i,rfl⟩

theorem idempotent (i:Components F):project F i.val=i:=by
  obtain ⟨_,j,rfl⟩:=i
  exact Subtype.ext (chosen F j).same

noncomputable def solutions (H:Flow.Listed F) (X:Avoids F x₁):
    {x:ι→ZMod 2//Avoids F x}≃(Components F→ZMod 2) where
  toFun := fun y i=>y.val i.val-x₁ i.val
  invFun := fun t=>⟨fun i=>t (project F i)+x₁ i,by
    apply (flips H X _).mpr
    intro i j u W
    have B:project F i=project F j:=Subtype.ext W.same
    simp [B]⟩
  left_inv := by
    intro y
    apply Subtype.ext
    funext i
    have B:=(flips H X _).mp y.property _ _ _ (chosen F i)
    change y.val (root F i)-x₁ (root F i)+x₁ i=y.val i
    rw [←B,sub_add_cancel]
  right_inv := by
    intro t
    funext i
    simp [idempotent]

theorem total [Fintype ι] (H:Flow.Listed F) (V:Valid F):
    (univ.filter (Avoids F)).card=2^Fintype.card (Components F):=by
  rw [←Fintype.card_subtype]
  simpa [ZMod.card] using Fintype.card_congr (solutions H (V.color H))

#print axioms flips
#print axioms total

end Switch

end Repair

end Torus.Compression
