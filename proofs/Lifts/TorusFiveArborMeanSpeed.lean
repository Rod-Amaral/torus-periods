import TorusFiveArborMeanSystem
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

namespace Mean
open scoped Pointwise
variable {A₀ B₀ C₀:Finset (ZMod p)} {q u₁ v₁ t₁:ZMod p} {i₁ j₁:ℕ}

open Torus.Decomposition
variable {F G:ℕ→ZMod p} {C₁ C₂ C₃:ZMod p}

noncomputable def speed (a d:ℕ) (z:ℕ→ℤ) (x:ℕ):ZMod 3:=
  if ∃S:ℤ,Outer 3 a d z x S ∧ (S:ZMod 3)=1 then 2 else 1

theorem steady (a d:ℕ) (z:ℕ→ℤ):coherent 3 a d z (speed a d z):=by
  intro i X j Y B
  have E:(∃S:ℤ,Outer 3 a d z i S ∧ (S:ZMod 3)=1) ↔
      (∃S:ℤ,Outer 3 a d z j S ∧ (S:ZMod 3)=1):=
    ⟨fun ⟨S,V,M⟩=>⟨S,B.reverse.transfer V,M⟩,fun ⟨S,V,M⟩=>⟨S,B.transfer V,M⟩⟩
  simp only [speed,E]

theorem moving (a d:ℕ) (z:ℕ→ℤ) (x:ℕ):speed a d z x≠0:=by
  unfold speed
  split <;>decide

theorem chosen_speed (A:Single 3 a d z)
    (X:x<3^(a+1)) (Y:y<3^(a+1)) (I:x≠y) (B:Bundle 3 a d z x y)
    (U:Outer 3 a d z x S):speed a d z x≠(S:ZMod 3):=by
  unfold speed
  split
  next H=>
    obtain ⟨T,K,L⟩:=H
    have V:=(ZMod.intCast_eq_intCast_iff S T 3).mpr (A _ X _ Y I B _ _ U K)
    rw [V,L]
    decide
  next H=>exact fun V=>H ⟨S,U,V.symm⟩

noncomputable def put (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (F G:ℕ→ZMod p) (x:ℕ):ZMod p:=
  F x+G x*(Digit.first p a x-avg p a d z (Digit.first p a) x)

theorem gap (I:coherent p a d z F) (J:coherent p a d z G)
    (X:x<p^(a+1)) (Y:y<p^(a+1)) (B:Bundle p a d z x y):
    put p a d z F G y-put p a d z F G x=G x*(Digit.first p a y-Digit.first p a x):=by
  have K:=avg_constant p a d z (Digit.first p a) _ X _ Y B
  rw [put,put,←K,←I _ X _ Y B,←J _ X _ Y B]
  ring

theorem neutral (I:coherent p a d z F) (J:coherent p a d z G)
    (X:x<p^(a+1)) (N:((members p a d z x).card:ZMod p)≠0):
    avg p a d z (put p a d z F G) x=F x:=by
  let M:=members p a d z x
  have L (i:ℕ) (Z:i∈M):put p a d z F G i=
      F x+G x*(Digit.first p a i-avg p a d z (Digit.first p a) x):=by
    obtain ⟨Y,B⟩:=member.mp Z
    rw [put,←I _ X _ Y B,←J _ X _ Y B,←avg_constant _ _ _ _ _ _ X _ Y B]
  rw [avg,sum_congr rfl L,sum_add_distrib,←mul_sum,sum_sub_distrib,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,avg,mul_div_cancel₀ _ N,
    sub_self,mul_zero,add_zero,mul_div_cancel_left₀ _ N]

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
