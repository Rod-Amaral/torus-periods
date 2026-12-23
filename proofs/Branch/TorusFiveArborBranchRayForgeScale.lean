import TorusFiveArborBranchRayForestConclusion
namespace Torus.Pencil.Arbor.Depth.BranchRay.Forge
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

/-- Silence at the first d levels gives d relative digits throughout
    every subtree, hence for any color label. -/
theorem gain_of_silent (H:Feasible 3 (m+1) n z) (S:Silent 3 m d z):
    Gain (m+1) d z f A:=by
  induction m generalizing n z f with
  | zero=>
    exact ⟨fun x X _ y Y _=>S.decide_more (by decide) H 0 x X y Y (by simp),fun _=>trivial⟩
  | succ m ih=>
    exact ⟨fun x X _ y Y _=>S.decide_more (by decide) H 0 x X y Y (by simp),
      fun i=>ih ((H.raise_height (Nat.le_succ n)).restrict i) (S.down H.lip i)⟩

theorem over (H:Feasible 3 (a+1) (a+1+(b+d+1)) z)
    (Q:Flow.Budget 3 a b d M z)
    (L:3*M<6*(a+1)+Reserve.penalty a) (S:Silent 3 a d z):False:=by
  let f:ℕ→F:=fun _=>0
  have E:Solid 3 (a+1) f 0:=fun _ _=>rfl
  obtain ⟨x,X,_,V⟩:=Reserve.start H (gain_of_silent H S) E
  have K:=Q.three X
  have D:=Nat.mul_lt_mul_of_pos_right L (Nat.pow_pos (by decide:0<3) (n:=a))
  rw [pow_succ'] at V
  rw [add_mul] at D
  rw [show 2*(a+1)*(3*3^a)=6*(a+1)*3^a by ring] at V
  rw [mul_assoc 3 M] at D
  omega

structure Cup (a b d M:ℕ) (z:ℕ→ℤ) (f:ℕ→F):Prop where
  good:Feasible 3 (a+2) (a+2+(b+(d+1)+1)) z
  tint:Tint 3 (a+2) d z f
  budget:Flow.Budget 3 (a+1) b (d+1) M z

theorem Cup.down (G:Cup (a+1) b (d+1) M z f) (i:F):
    Cup a (b+1) d M (child z i) (f ∘ put i):=by
  refine ⟨?_,G.tint.down G.good.lip i,G.budget.down G.good (prefix_tint G.tint) i⟩
  have H:=G.good
  rw [show a+1+2+(b+(d+1+1)+1)=a+2+(b+1+(d+1)+1)+1 by omega] at H
  exact H.restrict i

theorem Cup.threshold (G:Cup a b d M z f)
    (L:3*M<6*(a+1)+Reserve.penalty a)
    (S:Solid 3 (a+1) (f ∘ put i) A) (R:r≠0):
    2*Matrix.rays (matrix f (a+1)) i A r≤3^(a+1):=by
  have H:=G.good
  rw [show a+2+(b+(d+1)+1)=a+1+(b+1+d+1)+1 by omega] at H
  have F₁:=H.restrict i
  have P:Prefix 3 (a+1) d (child z i):=by
    intro x X y Y
    have D:=(G.tint.diff (put_lt i X) (put_lt i Y)).mp ((S _ X).trans (S _ Y).symm)
    rw [dy G.good.lip,pow_succ'] at D
    exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp D
  by_contra! N
  have B:Silent 3 a (d+1) (child z i):=by
    apply prefixSilent F₁ P R
    apply P.gap F₁.lip
    intro x X
    have K:=Peak.limit G.good G.tint R (i:=i) (A:=A) X (S _ X)
    rw [pow_succ'] at N K
    omega
  apply over F₁ (G.budget.down G.good (prefix_tint G.tint) i) L
  exact fun x X d K=>B x X d (by omega)

end Torus.Pencil.Arbor.Depth.BranchRay.Forge
