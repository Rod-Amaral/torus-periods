import TorusFiveArborBranchRayFernSixteen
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


theorem Rows.extra (G:Rows a z f L) (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) (a+1) z f)
    (Q:(L i).win A=3^a) (V:0<(merge L).win B) (P:Apart a f i A B)
    (Y:A≠C) (Z:B≠C) (R:r≠0) (X:x<3^(a+1)) (D:f (put i x)=A):
    3*load (a+1) (a+1) r (child z i) x+matrix f (a+1) i C≤2*3^a:=by
  let l:=i+(B-A)/r
  have I:i≠l:=Ne.symm (by simp [l,div_ne_zero (sub_ne_zero.mpr P.diff.symm) R])
  have E:B-A=r*(l-i):=by
    rw [show l-i=(B-A)/r from add_sub_cancel_left _ _,mul_div_cancel₀ _ R]
  obtain ⟨h,J,K⟩:=Torus.Pencil.Trio.other I
  have S:=G.sees P.diff Y Z P.third
  have W:=G.limits H T
  have N:=W.neighbor K.symm P.diff Y Z Q (by positivity) V S
  have U:=W.rules.first h l i B A C J K I.symm P.diff.symm Z Y N
  have M:=Peak.limit H T (i:=i) R X D
  rw [rays_ext _ I K.symm J.symm,←E,add_sub_cancel] at M
  have L₁:matrix f (a+1) l A+matrix f (a+1) l B=3^(a+1):=(P.off _ I).total P.diff
  have L₂:=(W.scale i).mass
  rw [Braid.row _ P.diff Y Z,Q] at L₂
  rw [pow_succ'] at M L₁
  have :=(W.scale l).room A
  unfold matrix at *
  rw [(G i).model.count]
  rw [(G l).model.count] at L₁
  omega

theorem from_row (Q:OpenTips 3 f) (H:Feasible 3 4 n z) (T:Tint 3 4 3 z f)
    (P:groupSize 3 4 f A=54)
    (D:∀r:F,r≠0 → ∀x<3^4,f x=A → load 4 4 r z x<18)
    (U:¬PartialPrefix 3 4 5 z f A) (i:F):
    ∃n:ℕ,Deviant (child z i) (f ∘ put i) A n:=by
  have K:=H.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have V:groupSize 3 3 (f ∘ put i) A=18:=Q.level P i
  have E:=T.down H.lip i
  refine ⟨n,H.restrict i,E,Q.down i,V,?_,?_⟩
  · exact OpenTips.shade (f:=f) (i:=i) (a:=0) (m:=2) Q H T
      (Reciprocal.Block.same 3 3 (child z i)) (agree_digit E A)
  intro W
  apply U
  apply Peak.gather H.lip (agree_digit T A) W (by omega)
  rw [V];exact D

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
