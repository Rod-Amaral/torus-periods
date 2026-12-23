import TorusFiveArborOrbitRayUniversal
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

variable [Fintype I] {d:(ZMod 3)→F} {g:(ZMod 3)→Fin t}

def sheared (c:F) (A:Point):Point:=(A.1-c.val*A.2,A.2)

omit [Fintype I] in
theorem unshear {A B C:Point} (L:Line 3 (3^(b+1)) (sheared c A) (sheared c B) (sheared c C)):
    Line 3 (3^(b+1)) A B C:=by
  obtain ⟨i,j,u,v,hx,hy,hz,hw⟩:=L
  have E {l:ℤ} {D:Point} (G:(sheared c D).1-(sheared c A).1≡ l*u [ZMOD (3:ℕ)])
      (H:(sheared c D).2-(sheared c A).2≡ l*v [ZMOD (3^(b+1):ℕ)]):
      D.1-A.1 ≡ l*(u+c.val*v) [ZMOD (3:ℕ)]:=by
    have Y:=(H.of_dvd (show (3:ℤ)∣(3^(b+1):ℕ) by rw [pow_succ,Nat.cast_mul];exact dvd_mul_left _ _))
    have R:=G.add (Y.mul_left (c.val:ℤ))
    simp only [sheared] at R
    convert R using 1 <;>ring
  exact ⟨i,j,u+c.val*v,v,E hx hy,hy,E hz hw,hw⟩

theorem collide (H:Rainbow 3 (3^(b+1)) f w) (W:¬Form b t (Fintype.card I)) (c:F):
    ∃i j,i≠j ∧ w i=w j ∧ slope f c i=slope f c j:=by
  by_contra! L
  apply W
  apply form (fun i=>sheared c (f i)) w le_rfl (by simp)
  · intro i j E C
    by_contra J
    apply L i j J E
    simpa [sheared,slope,top,col] using C
  intro i j k ij ik jk E G
  exact (H _ _ _ ij ik jk (unshear G)).1 E

omit [Fintype I] in
theorem scarce (H:Rainbow 3 (3^(b+1)) f w) (Y:i≠j) (E:w i=w j)
    (Q:slope f c i=slope f c j) (K:slope f c i=slope f c l):l=i ∨ l=j:=by
  by_contra! R
  exact (H i j l Y R.1.symm R.2.symm (slanted Q K)).1 E

end Torus.Near.Trit
