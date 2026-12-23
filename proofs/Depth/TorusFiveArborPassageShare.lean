import TorusFiveArborPassageCost
import TorusFiveArborBranchRayForayCounts
namespace Torus.Pencil.Arbor.Depth.Passage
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

open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
set_option maxHeartbeats 2100000
open Torus.Pencil.Arbor.Depth.BranchRay.Foray

theorem full_sums (f:ℕ→F) (A i:F) (m:ℕ):
    rays (matrix f m) i A 1+rays (matrix f m) i A 2+groupSize 3 (m+1) f A =
      2*3^m+matrix f m i A:=by
  have K:=charges f A m (i:=i) (l:=i+1) (h:=i-1) (by simp) (Ne.symm (by simp))
    ((show ∀i:F,i+1≠i-1 by decide) i)
  rw [show -(1:F)=2 by decide] at K
  rw [row_sum (i:=i) m f A zero_ne_one]
  unfold matrix at *
  omega

theorem portion (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (V:groupSize 3 5 g B=162) (M:matrix g 4 l B=54)
    (X:x<3^4) (C:g (put l x)=B) (J:135≤need 4 3 4 (child (child z i) l) x):
    (Flow.toll 3 4 (child (child z i) l) x 4 1+Flow.toll 3 4 (child (child z i) l) x 4 2=36 ∨
      (5≤Flow.toll 3 4 (child (child z i) l) x 4 1 ∧ Flow.toll 3 4 (child (child z i) l) x 4 1≤18 ∧
       5≤Flow.toll 3 4 (child (child z i) l) x 4 2 ∧ Flow.toll 3 4 (child (child z i) l) x 4 2≤18)):=by
  have D:matrix f 5 i A=243:=full_size S
  have Y:=put_lt l X
  have P₁:=combined H T Q X (S _ Y) C one_ne_zero
  have P₂:=combined H T Q X (S _ Y) C (by decide:(2:F)≠0)
  have L₁:=full_sums f A i 5
  have L₂:=full_sums g B l 4
  have N:¬Solid 3 5 g B:=fun D₀=>by have :=full_size D₀;norm_num at this;omega
  apply tight (b:=rays (matrix f 5) i A 1) (c:=rays (matrix f 5) i A 2)
    (x:=rays (matrix g 4) l B 1) (y:=rays (matrix g 4) l B 2) _ _ _ _ _ P₁ P₂
  · have K:=Groups.price_step H.lip (agree_digit T A) (i:=i) Y (S _ Y) 2
    have Z:=Groups.price_step (Lip.sub H.lip i) (agree_digit Q B) (i:=l) X C 2
    have U:Flow.Budget 3 5 2 5 7 z:=Flow.root_budget H rfl
    have E:=U.three (put_lt i Y)
    rw [flow_parts] at J
    rw [D] at L₁
    unfold matrix at D M
    norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reducePow] at K Z E L₁ J
    omega
  · have :=Foray.row_bound H T S one_ne_zero Q N
    norm_num only [Nat.reduceAdd,Nat.reducePow] at this
    omega
  · have :=Foray.row_bound H T S (by decide:(2:F)≠0) Q N
    norm_num only [Nat.reduceAdd,Nat.reducePow] at this
    omega
  · norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reducePow] at L₂
    omega
  · intro E
    have :=Foray.line_eq H T S one_ne_zero E Q l B
    norm_num only [Nat.reducePow] at this
    omega
  intro E
  have :=Foray.line_eq H T S (by decide:(2:F)≠0) E Q l B
  norm_num only [Nat.reducePow] at this
  omega

end Torus.Pencil.Arbor.Depth.Passage
