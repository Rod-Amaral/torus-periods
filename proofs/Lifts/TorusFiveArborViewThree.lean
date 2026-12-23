import TorusFiveArborViewBoard
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Digit
open Torus.Decomposition
variable {F G B₀ B₁ X₀ Y₀:ℕ→ZMod p} {q:ZMod p} {P₀:Finset ℕ}

open Trine
variable {r₀ u₀ t₀ c₀ i₁ j₁ k₁:ZMod p} {ρ:ℕ≃ℕ}

theorem triple (U:P₀.card≤3) (X:x∈P₀) (Y:y∈P₀) (Z:o∈P₀)
    (I:x≠y) (J:x≠o) (K:y≠o) (V:u∈P₀):u=x ∨ u=y ∨ u=o:=by
  have C:({x,y,o}:Finset ℕ)⊆P₀:=by intro i h;simp at h;grind
  have D:({x,y,o}:Finset ℕ).card=3:=by simp [I,J,K]
  rw [←eq_of_subset_of_card_le C (U.trans_eq D.symm)] at V
  simpa using V

omit [Fact p.Prime] in
theorem fixed (U:P₀.card≤3) (X:x∈P₀) (Y:y∈P₀) (Z:o∈P₀)
    (I:x≠y) (J:x≠o) (K:y≠o) (L:G x=G y) (R:G x=G o)
    (V:u∈P₀):G x=G u:=by
  rcases triple U X Y Z I J K V with rfl|rfl|rfl
  · rfl
  · exact L
  exact R

omit [Fact p.Prime] in
theorem spread₃ (U:P₀.card≤3) (X:x∈P₀) (Y:y∈P₀) (Z:o∈P₀)
    (I:x≠y) (J:x≠o) (K:y≠o) (A:F x≠F y) (B:F x≠F o) (C:F y≠F o):Spread P₀ F:=by
  intro i D j E N
  have L:=triple U X Y Z I J K D
  have M:=triple U X Y Z I J K E
  grind

theorem nowhere (U:P₀.card≤3) (X:x∈P₀) (Y:y∈P₀) (Z:o∈P₀)
    (R:X₀ o-X₀ x=r₀*(X₀ y-X₀ x)) (A:F o-F x≠r₀*(F y-F x)):Arcs P₀ X₀ F:=by
  intro i V j W k T I J K s M N
  have Q:=fixed U V W T I J K M N X
  have B:=Q.symm.trans (fixed U V W T I J K M N Y)
  have C:=Q.symm.trans (fixed U V W T I J K M N Z)
  rw [axis,axis] at B C
  apply A
  linear_combination r₀*B-C+s*R

theorem apply_arc (U:P₀.card≤3) (X:x∈P₀) (Y:y∈P₀) (Z:o∈P₀)
    (I:x≠y) (J:x≠o) (K:y≠o) (R:X₀ o-X₀ x=r₀*(X₀ y-X₀ x))
    (T:t₀≠0) (A:F x=c₀+t₀*i₁) (B:F y=c₀+t₀*j₁) (C:F o=c₀+t₀*k₁)
    (E:Trine.Arc r₀ i₁ j₁ k₁):Spread P₀ F ∧ Arcs P₀ X₀ F:=by
  constructor
  · refine spread₃ U X Y Z I J K ?_ ?_ ?_
    · rw [A,B]
      exact mt (fun L=>mul_left_cancel₀ T (add_left_cancel L)) E.1
    · rw [A,C]
      exact mt (fun L=>mul_left_cancel₀ T (add_left_cancel L)) E.2.1
    rw [B,C]
    exact mt (fun L=>mul_left_cancel₀ T (add_left_cancel L)) E.2.2.1
  apply nowhere U X Y Z R
  rw [A,B,C]
  intro L
  apply E.2.2.2
  apply mul_left_cancel₀ T
  linear_combination L

end Digit

end View

end Switch

end Torus.Compression.Repair.Prune
