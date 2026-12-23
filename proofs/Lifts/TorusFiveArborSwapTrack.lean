import TorusFiveArborSwapMate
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

omit [Fact p.Prime] in
theorem slope_change (A:Same p a x y) (B:R≡S [ZMOD (p:ℤ)]):
    (p:ℤ)^d*R*((y:ℤ)-x)≡(p:ℤ)^d*S*((y:ℤ)-x) [ZMOD (p:ℤ)^(a+1+d)]:=by
  rw [Int.modEq_iff_dvd,←sub_mul,←mul_sub,show a+1+d=d+1+a by omega,pow_add _ (d+1),pow_succ]
  exact mul_dvd_mul (mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp B)) A

omit [Fact p.Prime] in
theorem Can.track (C:Can p a d z) (X:x<p^(a+1)) (A:Outer p a d z x S):
    z (mate p a d z x)-change p a d z x≡
      (p:ℤ)^d*S*((mate p a d z x:ℤ)-x) [ZMOD (p:ℤ)^(a+1+d)]:=by
  rw [changed X,sub_sub_cancel]
  rcases partner p a d z x with E|⟨Y,T⟩
  · simp [E]
  exact slope_change T.2.1 ((C.direction X Y T).2.1 S A).symm

omit [Fact p.Prime] in
theorem Can.back (C:Can p a d z) (X:x<p^(a+1)) (Y:y<p^(a+1))
    (A:Outer p a d z x S) (B:Outer p a d z y S) (M:Meet p d (a+1+d) (change p a d z) S x y):
    Meet p d (a+1+d) z S (mate p a d z x) (mate p a d z y):=by
  have E:=Int.ModEq.add ((C.track Y B).sub (C.track X A)) M
  rw [←mul_sub,←mul_add] at E
  unfold Meet
  convert E using 1 <;>ring

theorem Can.free (C:Can p a d z) (Q:Small p a d z)
    (H:Feasible p (a+1) (a+1+(d+1)) z) (V:Lip p (change p a d z)):
    Feasible p (a+1) (a+1+(d+1)) (change p a d z):=by
  refine ⟨V,?_⟩
  intro x X y Y o Z I J K L
  have P:=low p a d z
  obtain ⟨S,A,B⟩:=affine P H X Y Z I J K L
  have D:=A.swap.next B
  have F:=outside P Q X Y Z I J K A B
  have G:=outside P Q Y Z X K I.symm J.symm D A.swap
  have W:=outside P Q Z X Y J.symm K.symm I B.swap D.swap
  exact H.free _ (partner_lt X) _ (partner_lt Y) _ (partner_lt Z) (Q.ne X Y I)
    (Q.ne X Z J) (Q.ne Y Z K) ((C.back X Y F G A).line (C.back X Z F W B))

theorem lip (D:0<d) (H:Lip p z):Lip p (change p a d z):=by
  have P:Preserve p (a+1) z (change p a d z) (fun _=>d-1):=by
    intro i X
    rw [show a+1+(d-1)=a+d by omega]
    exact low p a d z _ X
  apply Prune.lip (k:=0) P H (fun i X=>⟨i,X,Nat.ModEq.refl _,rfl⟩)
  intro i
  simp only [change,Nat.mod_mod]

end Switch

end Torus.Compression.Repair.Prune
