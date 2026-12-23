import TorusFiveArborOrbitMake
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

theorem curve {u v s:ZMod p} (I:u≠v) (H:v^2-u^2=s*(v-u)):v+u=s:=by
  apply mul_right_cancel₀ (sub_ne_zero.mpr I.symm)
  rw [←H]
  ring

theorem internal (A:Legal 3 a d z) (T:ℕ→ZMod 3):Local 3 a d (assemble a d z T):=by
  intro i X j Y l Z I J K E G S M N
  have P:=keep a d z T
  have B:=pins E (P.base X Y M)
  have C:=pins G (P.base X Z N)
  by_cases U:∃S,Outer 3 a d z i S
  · have R:({i,j,l}:Finset ℕ)⊆members 3 a d z i:=by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨own X _ _,member.mpr ⟨Y,B⟩,member.mpr ⟨Z,C⟩⟩
    have V:=(card_le_card R).trans_lt (A.1 _ X U)
    simp [I,J,K] at V
  have V:¬∃S,Outer 3 a d z j S:=fun ⟨s,D⟩=>U ⟨s,B.transfer D⟩
  have W:¬∃S,Outer 3 a d z l S:=fun ⟨s,D⟩=>U ⟨s,C.transfer D⟩
  have L:=(Digit.meet (P.same X Y B)).mp M
  have R:=(Digit.meet (P.same X Z C)).mp N
  rw [read X,read Y,chooseDigit,chooseDigit,ite_eq_right U,ite_eq_right V] at L
  rw [read X,read Z,chooseDigit,chooseDigit,ite_eq_right U,ite_eq_right W] at R
  exact Digit.first_ne Y Z K (E.symm.next G)
    (add_right_cancel ((curve (Digit.first_ne X Y I E) L).trans
      (curve (Digit.first_ne X Z J G) R).symm))

theorem works (D:0<d) (H:Lip 3 z) (E:Base 3 a d z) (A:Legal 3 a d z)
    (I:coherent 3 a d z T) (L:System 3 a d z T):
    Feasible 3 (a+1) (a+1+(d+1)) (assemble a d z T):=by
  have P:=keep a d z T
  have V:=no_pair I A
  apply clear E P (adapt D H _ _) (internal A T) V
  apply (centers_iff P).mpr
  apply (collapse P V).mpr
  intro i j o e S K
  rw [linear,true_avg I A K.left (S:=S) ⟨_,K.mid,K.xy,K.first⟩,
    true_avg I A K.mid (S:=S) ⟨_,K.left,mt Same.symm K.xy,K.first.swap⟩,
    true_avg I A K.right (S:=S) ⟨_,K.left,mt Same.symm K.xo,K.second.swap⟩]
  exact L _ _ _ _ _ K

end Last

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
