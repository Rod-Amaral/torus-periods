import TorusFiveArborPerfectLayers
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}


structure Tree (X:ι→ι→ℕ) : Prop where
  swap : ∀u v,X u v=X v u
  through : ∀u v w,min (X u v) (X v w) ≤ X u w

def Conflict (X Y:ι→ι→ℕ) (c:ι→ℕ) (u v:ι) :=
  X u v + max (c u) (c v) ≤ Y u v

theorem symmetry (A:Tree X) (B:Tree Y) (H:Conflict X Y c u v):Conflict X Y c v u:=by
  rw [Conflict,A.swap v,B.swap v,max_comm]
  exact H

theorem noPath (A:Tree X) (B:Tree Y) (U:c u≤c v) (V:c v≤c x) (W:c v≤c y)
    (F:Conflict X Y c u y) (G:Conflict X Y c y x) (H:Conflict X Y c v x)
    (I:¬Conflict X Y c u x) (J:¬Conflict X Y c v y) (K:¬Conflict X Y c u v) :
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
  unfold Conflict at *
  omega

theorem close (A:Tree X) (B:Tree Y) (U:c u≤c v) (V:c v≤c x)
    (F:Conflict X Y c u x) (G:Conflict X Y c v x) (K:¬Conflict X Y c u v) :
    X v x+c x≤Y u v :=by
  have P:=A.through u v x
  have Q:=B.through u x v
  rw [B.swap x v] at Q
  unfold Conflict at *
  omega

theorem capture (A:Tree X) (B:Tree Y) (U:c u≤c v) (V:c v≤c x)
    (H:Conflict X Y c v x) (K:¬Conflict X Y c u v)
    (C:X v x+c x≤Y u v) : Conflict X Y c u x:=by
  have P:=A.through v u x
  rw [A.swap v u] at P
  have Q:=B.through u v x
  unfold Conflict at *
  omega

end Threshold

end Torus.Decomposition
