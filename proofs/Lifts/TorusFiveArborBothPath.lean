import TorusFiveArborUltraPair
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}

namespace Both
variable {f g:ι→ℕ}


def Joint (c f g:ι→ℕ) : Prop :=
  ∀u v,c u≤c v → f u≤f v ∧ g u≤g v

def Edge (X Y:ι→ι→ℕ) (f g:ι→ℕ) (u v:ι) :=
  X u v + min (f u) (f v) + max (g u) (g v) ≤ Y u v

theorem symmetry (A:Tree X) (B:Tree Y) (H:Edge X Y f g u v):Edge X Y f g v u:=by
  rw [Edge,A.swap v,B.swap v,min_comm,max_comm]
  exact H

theorem costs (J:Joint c f g) (U:c u≤c v) :
    Edge X Y f g u v ↔ X u v + f u + g v ≤ Y u v :=by
  rw [Edge,min_eq_left (J _ _ U).1,max_eq_right (J _ _ U).2]

set_option maxHeartbeats 1500000 in
theorem noPath (A:Tree X) (B:Tree Y) (J₁:Joint c f g) (U:c u≤c v) (V:c v≤c x) (W:c v≤c y)
    (F:Edge X Y f g u y) (G:Edge X Y f g y x) (H:Edge X Y f g v x)
    (I:¬Edge X Y f g u x) (J:¬Edge X Y f g v y) (K:¬Edge X Y f g u v) :
    False :=by
  have P₁:=A.through u x y
  have P₂:=A.through v y x
  have P₃:=A.through x u v
  have P₄:=A.through x v y
  rw [A.swap x y] at P₁
  rw [A.swap x u] at P₃
  rw [A.swap x y] at P₄
  have Q₁:=B.through u y x
  have Q₂:=B.through v x y
  have Q₃:=B.through u x v
  rw [B.swap x y] at Q₂
  rw [B.swap x v] at Q₃
  have L₁:=A.through u v y
  have L₂:=A.through u v x
  have L₃:=A.through v u x
  rw [A.swap v u] at L₃
  obtain ⟨F₁,G₁⟩:=J₁ _ _ U
  obtain ⟨F₂,G₂⟩:=J₁ _ _ V
  obtain ⟨F₃,G₃⟩:=J₁ _ _ W
  rw [costs J₁ (U.trans W)] at F
  rw [costs J₁ V] at H
  rw [costs J₁ (U.trans V)] at I
  rw [costs J₁ W] at J
  rw [costs J₁ U] at K
  unfold Edge at G
  omega

theorem close (A:Tree X) (B:Tree Y) (J₁:Joint c f g) (U:c u≤c v) (V:c v≤c x)
    (F:Edge X Y f g u x) (G:Edge X Y f g v x) (K:¬Edge X Y f g u v) :
    X v x+f u+g x≤Y u v :=by
  have P:=A.through u v x
  have Q:=B.through u x v
  rw [B.swap x v] at Q
  obtain ⟨F₁,G₁⟩:=J₁ _ _ U
  obtain ⟨F₂,G₂⟩:=J₁ _ _ V
  simp only [costs J₁ U,costs J₁ V,costs J₁ (U.trans V)] at *
  omega

theorem capture (A:Tree X) (B:Tree Y) (J₁:Joint c f g) (U:c u≤c v) (V:c v≤c x)
    (H:Edge X Y f g v x) (K:¬Edge X Y f g u v)
    (C:X v x+f u+g x≤Y u v) : Edge X Y f g u x:=by
  have P:=A.through v u x
  rw [A.swap v u] at P
  have Q:=B.through u v x
  obtain ⟨F₁,G₁⟩:=J₁ _ _ U
  obtain ⟨F₂,G₂⟩:=J₁ _ _ V
  simp only [costs J₁ U,costs J₁ V,costs J₁ (U.trans V)] at *
  omega


end Both

end Threshold

end Torus.Decomposition
