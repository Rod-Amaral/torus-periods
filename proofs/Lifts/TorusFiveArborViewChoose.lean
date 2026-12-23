import TorusFiveArborViewExchange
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

theorem normalize (X:x∈P₀) (Y:y∈P₀) (Z:o∈P₀) (I:x≠y) (J:x≠o) (K:y≠o)
    (E:Spread P₀ X₀) (Q:q≠0) (A:Arcs P₀ X₀ Y₀)
    (O:Spread P₀ (axis X₀ Y₀ q)) (B:Y₀ x=Y₀ y):
    ∃r u:ZMod p,Valid r u ∧ X₀ o-X₀ x=r*(X₀ y-X₀ x) ∧
      Y₀ o=Y₀ x+q*(X₀ y-X₀ x)*(r+u):=by
  have D:X₀ y-X₀ x≠0:=sub_ne_zero.mpr (E _ Y _ X I.symm)
  let r:=(X₀ o-X₀ x)/(X₀ y-X₀ x)
  let u:=(Y₀ o-Y₀ x)/(q*(X₀ y-X₀ x))-r
  have R:X₀ o-X₀ x=r*(X₀ y-X₀ x):=(div_mul_cancel₀ _ D).symm
  have T:Y₀ o=Y₀ x+q*(X₀ y-X₀ x)*(r+u):=by
    simp only [u,add_sub_cancel,mul_div_cancel₀ _ (mul_ne_zero Q D),add_sub_cancel]
  refine ⟨r,u,⟨?_,?_,?_,?_,?_⟩,R,T⟩
  · intro G
    apply E _ X _ Z J
    rw [G] at R
    linear_combination -R
  · intro G
    apply E _ Y _ Z K
    rw [G] at R
    linear_combination -R
  · intro G
    apply O _ X _ Z J
    rw [axis,axis]
    rw [G] at T
    linear_combination -T+q*R
  · intro G
    apply O _ Y _ Z K
    rw [axis,axis]
    rw [G] at T
    linear_combination -T+q*R-B
  intro G
  apply A _ X _ Y _ Z I J K 0 (by simp [axis,B])
  rw [G] at T
  simp [axis,T]

theorem two (P:∀i∈P₀,i=x ∨ i=y) (X:x∈P₀) (Y:y∈P₀) (I:x≠y)
    (E:Spread P₀ X₀) (Q:q≠0) (B:Y₀ x=Y₀ y) (H:(2:ZMod p)≠0):Finds P₀ X₀ Y₀ q:=by
  have G:exchange X₀ Y₀ q x y x≠exchange X₀ Y₀ q x y y:=by
    rw [swap_left,swap_right,←B]
    intro L
    apply mul_ne_zero H (mul_ne_zero Q (sub_ne_zero.mpr (E _ Y _ X I.symm)))
    linear_combination -L
  refine ⟨x,X,y,Y,?_,?_⟩
  · intro i D j F N
    have := P _ D
    have := P _ F
    grind
  intro i D j F k W L M N
  have A:=P _ D
  have C:=P _ F
  have U:=P _ W
  grind

theorem choose_swap (H:5<p) (M:p%3=2) (U:P₀.card≤3)
    (E:Spread P₀ X₀) (Q:q≠0) (A:Arcs P₀ X₀ Y₀)
    (O:Spread P₀ (axis X₀ Y₀ q)) (C:¬Spread P₀ Y₀):
    Finds P₀ X₀ Y₀ q:=by
  unfold Spread at C
  push Not at C
  obtain ⟨i,X,j,Y,I,B⟩:=C
  by_cases P:∀k∈P₀,k=i ∨ k=j
  · exact two P X Y I E Q B (nz H).1
  push Not at P
  obtain ⟨k,Z,J,K⟩:=P
  obtain ⟨r,u,V,R,T⟩:=normalize X Y Z I J.symm K.symm E Q A O B
  exact triangle U X Y Z I J.symm K.symm R
    (mul_ne_zero Q (sub_ne_zero.mpr (E _ Y _ X I.symm))) B T (ordinary H M V)

end Digit

end View

end Switch

end Torus.Compression.Repair.Prune
