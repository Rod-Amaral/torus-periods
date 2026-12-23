import TorusFiveArborBranchRayFrostImpact
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}


theorem Across.bound (V:Across M z f A) (H:Lip 3 z)
    (P:PartialPrefix 3 4 d z f A) (U:3<d) (W:d<6)
    (I:i≠h) (J:i≠l) (K:h≠l)
    (X:x<3^3) (E:f (put i x)=A) (D:tint 3 d z (put i x)=C)
    (G:Fixed 3 d z f A h B) (R:r≠0) (Y:B=C+r*(h-i)):
    3*(matrix f 3 h A+min (matrix f 3 h A) (matrix f 3 l A))≤2*M:=by
  by_cases Z:∃y<3^3,f (put l y)=A ∧ tint 3 d z (put l y)=C
  · obtain ⟨y,Y₀,D₀,Q⟩:=Z
    have L:=V d U W r R _ (put_lt i X) E _ (put_lt l Y₀) D₀
    have P₁:=G.hit H P I X E D Y
    have I₁:h-i=-(h-l):=(show ∀i h l:F,i≠h→i≠l→h≠l→h-i=-(h-l) by decide) i h l I J K
    have P₂:=G.hit H P K.symm Y₀ D₀ Q (r:=-r) (by rw [Y,I₁,mul_neg,neg_mul])
    norm_num only [Nat.reduceAdd] at P₁ P₂
    omega
  have P₁:=impact H P I J K X E D r
  have P₂:=impact H P I J K X E D (-r)
  have L:=V d U W r R _ (put_lt i X) E _ (put_lt i X) E
  rw [←Y,G.sum] at P₁
  rw [neg_mul r (l-i),←sub_eq_add_neg] at P₂
  have F₁:=together 3 f (tint 3 d z) A l C (mul_ne_zero R (sub_ne_zero.mpr J.symm)) Z
  norm_num only [Nat.reduceAdd] at P₁ P₂
  omega

theorem Path.peaked (G:Path 1 z f A B C) (Y:14≤matrix f 3 h A):
    ∃N:ℕ,5≤N ∧ Quorum.Pack 2 (f ∘ put h) A 1 N:=by
  obtain ⟨D,M,_⟩:=(G.down h).ledger
  refine ⟨D.win A,?_,M.win A⟩
  have :=M.scale.room A
  unfold matrix at Y
  rw [M.count] at Y
  norm_num at this
  omega

theorem Path.fixed (G:Path 1 z f A B C) (P:PartialPrefix 3 4 d z f A) (V:d<6)
    (Y:14≤matrix f 3 h A) (X:x<3^3) (E:f (put h x)=A):
    Fixed 3 d z f A h (tint 3 d z (put h x)):=by
  intro y U D
  exact Pure.z_tint (P _ (put_lt h X) E _ (put_lt h U) D)
    (child_same G.good.lip ((G.down h).price Y).agree V X E U D)

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
