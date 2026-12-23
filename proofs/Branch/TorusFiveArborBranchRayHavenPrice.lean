import TorusFiveArborBranchRayHavenRepeat
namespace Torus.Pencil.Arbor.Depth.BranchRay.Haven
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
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Gale
open Torus.Pencil.Arbor.Depth.BranchRay.Guyot
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.BranchRay.Harbor

theorem small (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f)
    (N:A≠B) (J:∀i u:F,matrix f m i u=k*Pure.count A B u) (L:0<k)
    (i:F) (R:r≠0) (X:x<3^m) (E:f (put i x)=A):load m d r (child z i) x<3^(m-1):=by
  have P:=Peak.limit H T R X E
  have W:0<Pure.count A B (A+r)+Pure.count A B (A-r):=by
    exact (show ∀a b r:F,a≠b → r≠0 → 0<Pure.count a b (a+r)+Pure.count a b (a-r) by decide) A B r N R
  rw [Matrix.rays,J,J,←mul_add] at P
  have V:=Nat.mul_pos L W
  cases m with
  | zero=>norm_num at P ⊢;omega
  | succ m=>rw [pow_succ'] at P;rw [Nat.succ_sub_one];omega

theorem pair (H:Feasible 3 2 10 z) (T:Tint 3 2 2 z f)
    (N:A≠B) (J:∀i u:F,matrix f 1 i u=Pure.count A B u)
    (D:∀r:F,r≠0→∀x<3^2,f x=A→load 2 3 r z x<3^1)
    (W:Screened 1 3 z f A r) (R:r≠0):
    ∃x<3^2,f x=A ∧ 7≤need 2 3 4 z x:=by
  have F₁:Fit 1 2 z f A:=fun _ X C _ Y E _=>agree_digit T A _ X C _ Y E
  have F₂:Fit 1 3 z f A:=by
    apply Fit.join H.lip
    intro i
    apply (subfit H.lip F₁ i).raise
    exact fun _ R _ X C=>small H T N (k:=1) (fun j u=>by rw [J,one_mul]) (by decide) i R X C
  have M (i:F):matrix f 1 i A=2:=by rw [J];simp [Pure.count,N.symm]
  have V:PartialPrefix 3 2 4 z f A:=W.uniform R H (agree_digit T A)
    (fun i=>by rw [M];decide) (whole_pair F₂ M)
  have F₃:=subfit H.lip (F₂.raise D) 0
  have P:PartialPrefix 3 1 4 (child z 0) (f ∘ put 0) A:=
    fun _ X C _ Y E=>F₃ _ X C _ Y E (by simp)
  have L:groupSize 3 1 (f ∘ put 0) A=2:=M 0
  obtain ⟨x,X,C,D₁⟩:=Summit.pair_fee (Lip.sub H.lip 0) P L 3
  have Y:=Groups.price_step H.lip V (i:=0) X C 3
  have U:groupSize 3 2 f A=6:=by rw [matrix_sum,sumcol,M,M,M]
  refine ⟨_,put_lt (0:F) X,C,?_⟩
  norm_num only [Nat.reduceAdd] at Y
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Haven
