import TorusFiveArborViewThree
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

def exchange (X₀ Y₀:ℕ→ZMod p) (q:ZMod p) (x y i:ℕ):ZMod p:=
  axis X₀ Y₀ q (Equiv.swap x y i)+q*X₀ i

theorem swap_left (X₀ Y₀:ℕ→ZMod p) (q:ZMod p) (x y:ℕ):
    exchange X₀ Y₀ q x y x=Y₀ y-q*(X₀ y-X₀ x):=by
  simp only [exchange,axis,Equiv.swap_apply_left]
  ring

theorem swap_right (X₀ Y₀:ℕ→ZMod p) (q:ZMod p) (x y:ℕ):
    exchange X₀ Y₀ q x y y=Y₀ x+q*(X₀ y-X₀ x):=by
  simp only [exchange,axis,Equiv.swap_apply_right]
  ring

theorem swap_other (X₀ Y₀:ℕ→ZMod p) (q:ZMod p) (I:o≠x) (J:o≠y):
    exchange X₀ Y₀ q x y o=Y₀ o:=by
  simp only [exchange,axis,Equiv.swap_apply_of_ne_of_ne I J,sub_add_cancel]

theorem ax_swap (X₀ Y₀:ℕ→ZMod p) (q:ZMod p) (x y i:ℕ):
    axis X₀ (exchange X₀ Y₀ q x y) q i=axis X₀ Y₀ q (Equiv.swap x y i):=by
  simp [exchange,axis]

theorem inside (X:x∈P₀) (Y:y∈P₀) (I:o∈P₀):Equiv.swap x y o∈P₀:=by
  by_cases H:o=x
  · rw [H,Equiv.swap_apply_left];exact Y
  by_cases L:o=y
  · rw [L,Equiv.swap_apply_right];exact X
  rwa [Equiv.swap_apply_of_ne_of_ne H L]

def Finds (P:Finset ℕ) (X₀ Y₀:ℕ→ZMod p) (q:ZMod p):Prop:=
  ∃i∈P,∃j∈P,Spread P (exchange X₀ Y₀ q i j) ∧ Arcs P X₀ (exchange X₀ Y₀ q i j)

theorem triangle (U:P₀.card≤3) (X:x∈P₀) (Y:y∈P₀) (Z:o∈P₀)
    (I:x≠y) (J:x≠o) (K:y≠o) (R:X₀ o-X₀ x=r₀*(X₀ y-X₀ x))
    (T:q*(X₀ y-X₀ x)≠0) (B:Y₀ x=Y₀ y)
    (C:Y₀ o=Y₀ x+q*(X₀ y-X₀ x)*(r₀+u₀)) (E:Trine.Swap r₀ u₀):Finds P₀ X₀ Y₀ q:=by
  rcases E with A|A|A
  · refine ⟨x,X,y,Y,apply_arc (c₀:=Y₀ x) U X Y Z I J K R T ?_ ?_ ?_ A⟩
    · rw [swap_left,←B];ring
    · rw [swap_right];ring
    rwa [swap_other _ _ _ J.symm K.symm]
  · refine ⟨x,X,o,Z,apply_arc (c₀:=Y₀ x) U X Y Z I J K R T ?_ ?_ ?_ A⟩
    · rw [swap_left,C,R];ring
    · rw [swap_other _ _ _ I.symm K,←B];ring
    rw [swap_right,R];ring
  refine ⟨y,Y,o,Z,apply_arc (c₀:=Y₀ x) U X Y Z I J K R T ?_ ?_ ?_ A⟩
  · rw [swap_other _ _ _ I J];ring
  · rw [swap_left,C,show X₀ o-X₀ y=r₀*(X₀ y-X₀ x)-(X₀ y-X₀ x) by linear_combination R];ring
  rw [swap_right,←B,show X₀ o-X₀ y=r₀*(X₀ y-X₀ x)-(X₀ y-X₀ x) by linear_combination R]
  ring

end Digit

end View

end Switch

end Torus.Compression.Repair.Prune
