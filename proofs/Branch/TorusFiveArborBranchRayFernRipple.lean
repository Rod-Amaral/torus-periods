import TorusFiveArborBranchRayFernOneSign
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fern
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


theorem OpenTips.shade {σ:ℕ→ℕ} {Z:ℕ→ℤ}
    (Q:OpenTips (a+(m+1)) f) (H:Feasible 3 (a+(m+1)+1) n z)
    (T:Tint 3 (a+(m+1)+1) d z f)
    (L:Reciprocal.Block 3 a (m+1) σ (child z i) Z)
    (P:PartialPrefix 3 (m+1) d Z (f ∘ put i ∘ σ) A):
    ∃r:F,r≠0 ∧ Screened m d Z (f ∘ put i ∘ σ) A r:=by
  let l:=i+1
  have I:i≠l:=by simp [l]
  have V:∃x<3^(a+(m+1)),f (put l x)≠A:=by
    by_contra! R
    apply Q
    apply ConstantClass.up (i:=l)
    have E:0<3^(a+(m+1)):=by positivity
    exact ⟨0,E,fun _ X _=>(R _ X).trans (R _ E).symm⟩
  obtain ⟨x,X,C⟩:=V
  let r:=(A-f (put l x))/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr C.symm) (sub_ne_zero.mpr I)
  have E:A-f (put l x)=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I)).symm
  exact ⟨r,R,screen H T I R E X rfl L P⟩

theorem OpenTips.ripple (Q:OpenTips 2 f) (H:Feasible 3 3 n z) (T:Tint 3 3 (d+2) z f)
    (V:groupSize 3 3 f A=18) (P:PartialPrefix 3 3 (d+4) z f A)
    (D:∀r:F,r≠0 → ∀x<3^3,f x=A → load 3 (d+4) r z x<6)
    (S:∀i:F,∃r:F,r≠0 ∧ Screened 1 (d+3) (child z i) (f ∘ put i) A r):
    PartialPrefix 3 3 (d+5) z f A:=by
  obtain ⟨i,l,h,B,I,J,K,Y,U,W⟩:=Q.matched V
  have E:groupSize 3 2 (f ∘ put i) A=6:=Q.level V i
  have K₁:=H.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have F₁:PartialPrefix 3 2 (d+4) (child z i) (f ∘ put i) A:=by
    have X:=descend H.lip P i
    have L:Fit 1 (d+2) (child z i) (f ∘ put i) A:=by
      intro u U₀ C v V₀ G _
      rw [add_comm 1]
      exact X _ U₀ C _ V₀ G
    have M:Fit 1 (d+3) (child z i) (f ∘ put i) A:=by
      apply L.raise
      intro r R x X₁ C
      have :=matched_load H T I J K Y (by omega) (by omega) R X₁ C
      norm_num only [Nat.reducePow] at this ⊢
      omega
    obtain ⟨r,R,S₁⟩:=S i
    have W₁ (h:F):matrix (f ∘ put i) 1 h A=2:=(Q.down i).level E h
    exact S₁.uniform R (H.restrict i) X (fun h=>by rw [W₁];decide) (whole_pair M W₁)
  apply Peak.gather H.lip P F₁ (by omega)
  rw [E];exact D

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
