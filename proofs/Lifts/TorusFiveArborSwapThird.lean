import TorusFiveArborSwapExclude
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

theorem opposite (A:¬(3:ℤ)∣X) (B:¬(3:ℤ)∣Y) (C:¬(3:ℤ)∣Y-X):
    Y≡-X [ZMOD (3:ℤ)]:=by
  have U:∀x y:ZMod 3,x≠0 → y≠0 → y-x≠0 → y= -x:=by decide
  change Y≡-X [ZMOD ((3:ℕ):ℤ)]
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_neg]
  apply U
  · exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd X 3).mp A
  · exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd Y 3).mp B
  rw [←Int.cast_sub]
  exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd (Y-X) 3).mp C

theorem third (A:Exact 3 e (Y-X)) (B:Exact 3 e (W-X)) (C:Exact 3 e (W-Y)):
    W-X≡-(Y-X) [ZMOD (3:ℤ)^(e+1)]:=by
  obtain ⟨i,I⟩:=A.1
  obtain ⟨j,J⟩:=B.1
  have P:=A.2
  have Q:=B.2
  have R:=C.2
  rw [I,pow_succ,Int.mul_dvd_mul_iff_left (by positivity)] at P
  rw [J,pow_succ,Int.mul_dvd_mul_iff_left (by positivity)] at Q
  rw [show W-Y=W-X-(Y-X) by ring,I,J,←mul_sub,pow_succ,Int.mul_dvd_mul_iff_left
    (by positivity)] at R
  rw [I,J,pow_succ,←mul_neg]
  exact (opposite P Q R).mul_left'

omit [Fact p.Prime] in
theorem Bundle.reverse (V:Bundle p a d z x y):Bundle p a d z y x:=⟨V.1.symm,V.2.symm⟩

omit [Fact p.Prime] in
theorem Bundle.past (V:Bundle p a d z x y) (W:Bundle p a d z x o):Bundle p a d z y o:=
  ⟨V.1.symm.next W.1,V.2.symm.trans W.2⟩

omit [Fact p.Prime] in
theorem close_exact (T:Short p (a+1) (d+1) z)
    (X:x<p^(a+1)) (Y:y<p^(a+1)) (I:x≠y) (V:Bundle p a d z x y):
    Exact p (a+d) (z y-z x):=by
  refine ⟨Int.modEq_iff_dvd.mp V.2,?_⟩
  rw [add_assoc]
  exact T x X y Y _ (Nat.lt_succ_self _) (exact_at X Y I V.1)

theorem no_three (T:Short 3 (a+1) (d+1) z)
    (H:Feasible 3 (a+1) (a+1+(d+1)) z):Small 3 a d z:=by
  intro x X y Y o O I J M N
  by_contra K
  have F:=exact_at X Y I M.1
  have A:=third F (exact_at X O J N.1) (exact_at Y O K (M.past N).1)
  have B:=third (close_exact T X Y I M) (close_exact T X O J N)
    (close_exact T Y O K (M.past N))
  obtain ⟨R,U⟩:=solve F (Int.modEq_iff_dvd.mp M.2) (a+1+d)
  apply H.free _ X _ Y _ O I J K
  apply U.line
  have G:=(A.mul_left' (c:=(3:ℤ)^d)).mul_left R
  rw [show a+1+d=a+d+1 by omega] at U ⊢
  rw [←pow_add,show d+(a+1)=a+d+1 by omega] at G
  unfold Meet
  apply B.trans
  apply (Int.ModEq.neg U).trans
  convert G.symm using 1 <;>ring

end Switch

end Torus.Compression.Repair.Prune
