import TorusFiveArborBranchRayFernZero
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


theorem tied (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (P:Strong a d z f i A) (Q:Strong a d z f l B)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:r≠0) (E:B-A=r*(l-i)) (F₁:C-A=r*(h-i))
    (W:Quorum.Pack a (f ∘ put i) A 1 N) (D:Quorum.Pack a (f ∘ put l) B 1 M)
    (Z:N+M=3^a) (x j:ℕ):Separated a d z f i h C r x j:=by
  intro q R₁ y Y t U L O
  have B₁:=silent H T P Q J.symm K.symm I R
    (by linear_combination -F₁) (by linear_combination E-F₁) U W D Z Y.1
  have V:=O.flip.follow L
  by_contra C₁
  have D₁:¬(3:ℤ)^(a+1)∣(put h y:ℤ)-put h t:=fun Z=>C₁ (one_less Z)
  have A₁:=Reciprocal.occupied (p:=3) V R₁ D₁ (by omega:a+1≤a+2)
  rw [dx,dy H.lip,wt_step,B₁,mul_zero] at A₁
  exact lt_irrefl _ A₁

theorem first (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (P:Strong a d z f i A) (Q:Strong a d z f l B)
    (I:i≠l) (J:i≠h) (K:l≠h) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (W:Quorum.Pack a (f ∘ put i) A 1 N) (D:Quorum.Pack a (f ∘ put l) B 1 M)
    (L:Quorum.Pack a (f ∘ put h) C j J₀) (F₁:N+M=3^a) (U₁:0<N):M+J₀≤3^a:=by
  obtain ⟨x,X⟩:=W.point U₁
  obtain ⟨r,R,E,F₂⟩:=Lens.different3 i l h A B C I.symm J.symm K O Y.symm Z.symm
  obtain ⟨U,L₁⟩:=project T (Q.separated H I R X.1) I E X D
  obtain ⟨V,S⟩:=project T (tied H T P Q I J K R E F₂ W D F₁ _ _) J F₂ X L
  exact outer H P Q I J K R X L₁ S

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
