import TorusFiveArborOrbitRate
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

namespace Last
open Torus.Square
variable {T:ℕ→ZMod 3} {P₀:Finset ℕ}

noncomputable def chooseDigit (a d:ℕ) (z:ℕ→ℤ) (F:ℕ→ZMod 3) (x:ℕ):ZMod 3:=
  if ∃S,Outer 3 a d z x S then put 3 a d z F (rate 3 a d z) x else (Digit.first 3 a x)^2

noncomputable def assemble (a d:ℕ) (z:ℕ→ℤ) (F:ℕ→ZMod 3) (x:ℕ):ℤ:=
  Digit.write 3 a d z (chooseDigit a d z F) (x%3^(a+1))

theorem keep (a d:ℕ) (z:ℕ→ℤ) (T:ℕ→ZMod 3):Low 3 a d z (assemble a d z T):=by
  intro i X
  rw [assemble,Nat.mod_eq_of_lt X]
  exact Digit.kept _ _ _ _ _ _ X

theorem read (X:x<3^(a+1)) (d:ℕ) (z:ℕ→ℤ) (T:ℕ→ZMod 3):
    Digit.last 3 a d (assemble a d z T) x=chooseDigit a d z T x:=by
  have E:=congrFun (Digit.saved 3 a d z (chooseDigit a d z T)) x
  rwa [Digit.last,assemble,Nat.mod_eq_of_lt X]

theorem adapt (D:0<d) (H:Lip 3 z) (a:ℕ) (T:ℕ→ZMod 3):Lip 3 (assemble a d z T):=by
  have P:Preserve 3 (a+1) z (assemble a d z T) (fun _=>d-1):=by
    intro i X
    rw [show a+1+(d-1)=a+d by omega]
    exact keep _ _ _ _ _ X
  apply Prune.lip (k:=0) P H (fun i X=>⟨i,X,Nat.ModEq.refl _,rfl⟩)
  intro i
  simp only [assemble,Nat.mod_mod]


theorem line_digit (X:x<3^(a+1)) (U:Outer 3 a d z x S) (T:ℕ→ZMod 3):
    Digit.last 3 a d (assemble a d z T) x=put 3 a d z T (rate 3 a d z) x:=by
  rw [read X,chooseDigit,ite_eq_left (show ∃S,Outer 3 a d z x S from ⟨S,U⟩)]

theorem no_pair (I:coherent 3 a d z T) (A:Legal 3 a d z):Avoid 3 a d z (assemble a d z T):=by
  intro i X j Y K E S M U
  have P:=keep a d z T
  have B:=pins E (P.base X Y M)
  have L:=(Digit.meet (P.same X Y B)).mp M
  rw [line_digit X U,line_digit Y (B.reverse.transfer U),gap I (consistent _ _ _ _) X Y B] at L
  exact unused A X Y K B U
    (mul_right_cancel₀ (sub_ne_zero.mpr (Digit.first_ne X Y K B.1).symm) L)

theorem true_avg (I:coherent 3 a d z T) (A:Legal 3 a d z)
    (X:x<3^(a+1)) (U:Outer 3 a d z x S):
    avg 3 a d z (Digit.last 3 a d (assemble a d z T)) x=T x:=by
  have E (i:ℕ) (K:i∈members 3 a d z x):Digit.last 3 a d (assemble a d z T) i=
      put 3 a d z T (rate 3 a d z) i:=
    line_digit (member.mp K).1 ((member.mp K).2.reverse.transfer U) _
  have N:((members 3 a d z x).card:ZMod 3)≠0:=
    cast_nonzero (card_pos.mpr ⟨_,own X _ _⟩) (A.1 _ X ⟨_,U⟩)
  rw [avg,sum_congr rfl E]
  exact neutral I (consistent _ _ _ _) X N

end Last

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
