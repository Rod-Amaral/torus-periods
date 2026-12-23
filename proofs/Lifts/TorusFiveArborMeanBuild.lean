import TorusFiveArborMeanSpeed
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

noncomputable def assembly (a d:ℕ) (z:ℕ→ℤ) (F:ℕ→ZMod 3) (x:ℕ):ℤ:=
  Digit.write 3 a d z (put 3 a d z F (speed a d z)) (x%3^(a+1))

variable {T:ℕ→ZMod 3}

theorem preserved (a d:ℕ) (z:ℕ→ℤ) (T:ℕ→ZMod 3):Low 3 a d z (assembly a d z T):=by
  intro i X
  rw [assembly,Nat.mod_eq_of_lt X]
  exact Digit.kept _ _ _ _ _ _ X

theorem digits (X:x<3^(a+1)) (d:ℕ) (z:ℕ→ℤ) (T:ℕ→ZMod 3):
    Digit.last 3 a d (assembly a d z T) x=put 3 a d z T (speed a d z) x:=by
  have E:=congrFun (Digit.saved 3 a d z (put 3 a d z T (speed a d z))) x
  rwa [Digit.last,assembly,Nat.mod_eq_of_lt X]

theorem compatible (D:0<d) (H:Lip 3 z) (a:ℕ) (T:ℕ→ZMod 3):Lip 3 (assembly a d z T):=by
  have P:Preserve 3 (a+1) z (assembly a d z T) (fun _=>d-1):=by
    intro i X
    rw [show a+1+(d-1)=a+d by omega]
    exact preserved _ _ _ _ _ X
  apply Prune.lip (k:=0) P H (fun i X=>⟨i,X,Nat.ModEq.refl _,rfl⟩)
  intro i
  simp only [assembly,Nat.mod_mod]

theorem separated (I:coherent 3 a d z T):Blank 3 a d z (assembly a d z T):=by
  intro i X j Y K B A
  have E:Digit.last 3 a d (assembly a d z T) i=Digit.last 3 a d (assembly a d z T) j:=
    (Digit.top ((preserved a d z T).same X Y B).2).mp A
  rw [digits X,digits Y] at E
  have U:=gap I (steady a d z) X Y B
  rw [E,sub_self] at U
  exact Digit.first_ne X Y K B.1
    (sub_eq_zero.mp ((mul_eq_zero.mp U.symm).resolve_left (moving a d z i))).symm

theorem avoid (I:coherent 3 a d z T) (R:Single 3 a d z):Avoid 3 a d z (assembly a d z T):=by
  intro i X j Y K A S M U
  have P:=preserved a d z T
  have B:=pins A (P.base X Y M)
  have L:=(Digit.meet (P.same X Y B)).mp M
  rw [digits X,digits Y,gap I (steady _ _ _) X Y B] at L
  exact chosen_speed R X Y K B U
    (mul_right_cancel₀ (sub_ne_zero.mpr (Digit.first_ne X Y K B.1).symm) L)

theorem average (I:coherent 3 a d z T) (Q:Small 3 a d z) (X:x<3^(a+1)):
    avg 3 a d z (Digit.last 3 a d (assembly a d z T)) x=T x:=by
  have E (i:ℕ) (K:i∈members 3 a d z x):Digit.last 3 a d (assembly a d z T) i=
      put 3 a d z T (speed a d z) i:=digits (member.mp K).1 _ _ _
  have B:=size Q X
  have N:((members 3 a d z x).card:ZMod 3)≠0:=cast_nonzero B.1 (by omega)
  rw [avg,sum_congr rfl E]
  exact neutral I (steady _ _ _) X N

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
