import TorusFiveArborPrune729
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
open Torus.Compression.Pivot.Majority.Rays.Local
variable {x y o:Fin (p^a)} {u v h₀:ℕ} {c:ℕ→ℕ} {w₀:ℕ→ℤ}

omit [Fact p.Prime] in
theorem lift_line (M:Peaks.Within p a D k z w u)
    (X:v<p^(a+1)) (Y:t<p^(a+1)) (Z:h₀<p^(a+1))
    (L:Line (p^(a+1)) (p^n) (pt p w v) (pt p w t) (pt p w h₀)):
    Line (p^(k+(a+1))) (p^((D+k)+n)) (pt p z (u+p^k*v)) (pt p z (u+p^k*t))
      (pt p z (u+p^k*h₀)):=by
  obtain ⟨r,s,l,h,A,B,C,E⟩:=L
  have H (j:ℕ) (g:ℤ) (Q:(j:ℤ)-v≡g*l [ZMOD (p^(a+1):ℕ)]):
      (↑(u+p^k*j):ℤ)-↑(u+p^k*v)≡g*((p:ℤ)^k*l) [ZMOD (p^(k+(a+1)):ℕ)]:=by
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,add_sub_add_left_eq_sub,←mul_sub,
      mul_left_comm g,pow_add _ k (a+1)]
    rw [Int.natCast_pow] at Q
    exact Q.mul_left'
  have V (j:ℕ) (J:j<p^(a+1)) (g:ℤ)
      (Q:(p:ℤ)*w j-p*w v≡g*h [ZMOD (p^n:ℕ)]):
      (p:ℤ)*z (u+p^k*j)-p*z (u+p^k*v)≡g*((p:ℤ)^(D+k)*h) [ZMOD (p^((D+k)+n):ℕ)]:=by
    rw [←mul_sub,Int.natCast_pow] at Q
    rw [←mul_sub,M.2 v X j J,mul_left_comm,mul_left_comm g,Int.natCast_pow,pow_add]
    exact Q.mul_left'
  exact ⟨r,s,p^k*l,p^(D+k)*h,H _ _ A,V _ Y _ B,H _ _ C,V _ Z _ E⟩

omit [Fact p.Prime] in
theorem need_three (S:Stable p a z c) (X:u<p^a) (Y:v<p^a) (Z:t<p^a)
    (I:u≠v) (J:u≠t) (K:v≠t)
    (L:Line (p^a) (p^(a+(b+1))) (pt p z u) (pt p z v) (pt p z t)):
    b<c u ∧ b<c v ∧ b<c t:=by
  have V:b<min (c u) (min (c v) (c t)):=lt_of_not_ge fun B=>
    S _ X _ Y _ Z I J K (lowerLine L (Nat.succ_le_succ B))
  exact ⟨by omega,by omega,by omega⟩

def Three (p a k u b:ℕ) (c:ℕ→ℕ):Prop:=
  ∃i<p^(a+1),∃j<p^(a+1),∃l<p^(a+1),i≠j ∧ i≠l ∧ j≠l ∧
    b<c (u+p^k*i) ∧ b<c (u+p^k*j) ∧ b<c (u+p^k*l)

theorem forced (S:Stable p (k+(a+1)) z c) (M:Peaks.Within p a D k z w u)
    (V:Lip p w) (T:a+1+(b+1)<heightIndex p (a+1)):
    Three p a k u (D+b) c:=by
  have F:¬Feasible p (a+1) (a+1+(b+1)) w:=fun A=>T.not_ge ((feasible_iff (by omega:0<a+1) (by omega:a+1≤a+1+(b+1))).mp ⟨_,A⟩)
  by_contra G
  apply F
  refine ⟨V,?_⟩
  intro i X j Y l Z I J K L
  have R:=lift_line M X Y Z L
  rw [show D+k+(a+1+(b+1))=k+(a+1)+(D+b+1) by omega] at R
  have N {x y:ℕ} (D:x≠y):u+p^k*x≠u+p^k*y:=
    fun Q=>D (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (prime p).pos) (Nat.add_left_cancel Q))
  exact G ⟨i,X,j,Y,l,Z,I,J,K,need_three S (M.lt X) (M.lt Y) (M.lt Z) (N I) (N J) (N K) R⟩

end Torus.Compression.Repair.Prune
