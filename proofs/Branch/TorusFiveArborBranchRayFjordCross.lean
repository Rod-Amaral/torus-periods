import TorusFiveArborBranchRayFjordMirror
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fjord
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
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen

theorem rows (G:Atlas z f A B C) (i l h:F):
    matrix (localf f i l) 3 h A=12 ∨ matrix (localf f i l) 3 h A=15:=by
  have K:=fifteen729 G.grid.good G.grid.tint G.grid.varied i l h A
  have W:=G.plain_peer i l (G.noPeak i l) h
  have M:=(((G.grid.down i).down l).down h).full A
  unfold matrix at *
  norm_num only [localf,Nat.reduceAdd,Nat.reducePow] at *
  omega

theorem upper (G:Atlas z f A B C) (i l:F):groupSize 3 4 (localf f i l) A≤42:=by
  by_contra! R
  have Z:=rows G i l 0;have U:=rows G i l 1;have V:=rows G i l 2
  have M (h:F):matrix (localf f i l) 3 h A=15:=by
    rcases (show ∀h:F,h=0 ∨ h=1 ∨ h=2 by decide) h with rfl|rfl|rfl <;>
      rw [sizes,sum3] at R <;> unfold matrix at * <;> omega
  apply reject G i l (by omega) (M 0)
  apply (((Fen.start G.grid).down i).down l).dense _
    (G.plain_agree i l (G.noPeak i l)) (by decide)
  intro h
  change 3^3<2*matrix (localf f i l) 3 h A
  rw [M]
  decide

def Cross (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∀d:ℕ,2<d→d<5→∀r:F,r≠0→∀x<3^4,f x=A→∀y<3^4,f y=A→
    3*(load 4 d r z x+load 4 d (-r) z y)≤84

theorem across (G:Atlas z f A B C) (i l:F):
    Cross (localz z i l) (localf f i l) A:=by
  have V:Roof 42 f A:=upper G
  intro d K U r R x X E y Y D
  have H:Feasible 3 6 14 z:=G.grid.good
  have T:Tint 3 6 4 z f:=G.grid.tint
  unfold localz
  rcases (show d=3 ∨ d=4 by omega) with rfl|rfl
  · have L:=two_limit (H.restrict i) (T.down H.lip i) R (i:=l) X E Y D
    exact L.trans (by
      have :=V i (l+1);have :=V i (l-1)
      unfold weight matrix at *
      omega)
  have L:=two_limit H T R (i:=i) (put_lt l X) E (put_lt l Y) D
  rw [load_step (Lip.sub H.lip i),load_step (Lip.sub H.lip i)] at L
  have :=V.outer (i+1);have :=V.outer (i-1)
  unfold matrix at *
  norm_num only [Nat.reduceAdd] at *
  omega

theorem Cross.bound (V:Cross z f A) (H:Lip 3 z)
    (P:PartialPrefix 3 4 d z f A) (U:2<d) (W:d<5)
    (I:i≠h) (J:i≠l) (K:h≠l)
    (X:x<3^3) (E:f (put i x)=A) (D:tint 3 d z (put i x)=C)
    (G:Fixed 3 d z f A h B) (R:r≠0) (Y:B=C+r*(h-i)):
    3*(matrix f 3 h A+min (matrix f 3 h A) (matrix f 3 l A))≤84:=by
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
  have F₁:=Frost.together 3 f (tint 3 d z) A l C (mul_ne_zero R (sub_ne_zero.mpr J.symm)) Z
  norm_num only [Nat.reduceAdd] at P₁ P₂
  omega

theorem Cross.same (V:Cross z f A) (H:Lip 3 z)
    (P:PartialPrefix 3 4 d z f A) (U:2<d) (W:d<5)
    (I:i≠h) (J:i≠l) (K:h≠l)
    (S:matrix f 3 h A=15) (T:matrix f 3 l A=15)
    (X:x<3^3) (E:f (put i x)=A) (G:Fixed 3 d z f A h B):
    B=tint 3 d z (put i x):=by
  by_contra Z
  let r:=(B-tint 3 d z (put i x))/(h-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr Z) (sub_ne_zero.mpr I.symm)
  have Y:B=tint 3 d z (put i x)+r*(h-i):=by
    rw [show r*(h-i)=B-tint 3 d z (put i x) from div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)]
    ring
  have E₁:=V.bound H P U W I J K X E rfl G R Y
  rw [S,T] at E₁
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fjord
