import TorusFiveArborSwapStuck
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

def Local (p a d:ℕ) (w:ℕ→ℤ):Prop:=
  ∀x<p^(a+1),∀y<p^(a+1),∀o<p^(a+1),x≠y → x≠o → y≠o →
    Same p a x y → Same p a x o → ∀S:ℤ,Meet p d (a+1+d) w S x y → ¬Meet p d (a+1+d) w S x o

def Avoid (p a d:ℕ) (z w:ℕ→ℤ):Prop:=
  ∀x<p^(a+1),∀y<p^(a+1),x≠y → Same p a x y → ∀S:ℤ,
    Meet p d (a+1+d) w S x y → ¬Outer p a d z x S

def Across (p a d:ℕ) (w:ℕ→ℤ):Prop:=
  ∀x<p^(a+1),∀y<p^(a+1),∀o<p^(a+1),¬Same p a x y → ¬Same p a x o → ¬Same p a y o →
    ∀S:ℤ,Meet p d (a+1+d) w S x y → ¬Meet p d (a+1+d) w S x o

omit [Fact p.Prime] in
theorem different (N:¬Same p a x y):x≠y:=by
  rintro rfl
  exact N (by simp [Same])

theorem checks (P:Low p a d z w) (F:Feasible p (a+1) (a+1+(d+1)) w):
    Local p a d w ∧ Avoid p a d z w ∧ Across p a d w:=by
  refine ⟨?_,?_,?_⟩
  · intro x X y Y o Z I J K _ _ S M N
    exact F.free _ X _ Y _ Z I J K (M.line N)
  · intro x X y Y I E S M A
    exact excluded F X Y I E M (P.external X A) (Int.ModEq.refl _)
  intro x X y Y o Z I J K S M N
  exact F.free _ X _ Y _ Z (different I) (different J) (different K) (M.line N)

omit [Fact p.Prime] in
theorem Avoid.join (V:Avoid p a d z w) (P:Low p a d z w)
    (X:x<p^(a+1)) (Y:y<p^(a+1)) (Z:o<p^(a+1)) (I:x≠y)
    (M:Meet p d (a+1+d) w S x y) (N:Meet p d (a+1+d) w S x o)
    (E:Same p a x y):Same p a x o:=by
  by_contra G
  exact V _ X _ Y I E _ M ⟨_,Z,G,P.base X Z N⟩

theorem split (P:Low p a d z w) (H:Feasible p (a+1) n z) (L:Lip p w):
    Feasible p (a+1) (a+1+(d+1)) w ↔ Local p a d w ∧ Avoid p a d z w ∧ Across p a d w:=by
  refine ⟨checks P,?_⟩
  rintro ⟨U,V,W⟩
  refine ⟨L,?_⟩
  intro x X y Y o Z I J K T
  obtain ⟨S,A,B⟩:=affine P H X Y Z I J K T
  by_cases E:Same p a x y
  · exact U _ X _ Y _ Z I J K E (V.join P X Y Z I A B E) _ A B
  by_cases G:Same p a x o
  · exact E (V.join P X Z Y J B A G)
  have D:¬Same p a y o:=fun R=>E (V.join P Y Z X K (A.swap.next B) A.swap R).symm
  exact W _ X _ Y _ Z E G D _ A B

end View

end Switch

end Torus.Compression.Repair.Prune
