import TorusFiveArborBranchRayFernPoll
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


def Rescue (a:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (L:F→Quorum.Poll):Prop:=
  ∀i A B:F,A≠B → (L i).win A=3^a → 0<(merge L).win B →
    Fit a (a+1) (child z i) (f ∘ put i) A

theorem Rows.up (G:Rows a z f L) (H:Feasible 3 (a+2) n z)
    (T:Tint 3 (a+2) (a+1) z f) (Q:Rescue a z f L):Ledger (a+1) z f (merge L):=by
  have K:=G.limits H T
  have V (i:F):Quorum.Model a (f ∘ put i) (L i):=(G i).model
  refine ⟨Quorum.Model.join V K.rules,by rw [pow_succ'];exact K.dense,?_⟩
  intro A Z
  obtain ⟨B,O,W⟩:∃B:F,A≠B ∧ 0<(merge L).win B:=by
    by_contra! R
    have I:A≠A+1:=by simp
    have J:A≠A-1:=Ne.symm (by simp)
    have E:A+1≠A-1:=(show ∀A:F,A+1≠A-1 by decide) _
    have M:=K.rules.scale.mass
    rw [Braid.row _ I J E] at M
    have :=R _ I;have :=R _ J
    rw [pow_succ'] at Z
    omega
  apply Fit.join H.lip
  intro i
  by_cases P:0<(L i).win A
  · have U:Fit a (a+1) (child z i) (f ∘ put i) A:=by
      rcases lt_or_eq_of_le ((G i).most A) with D|D
      · exact (G i).fit A D
      exact Q i A B O D W
    exact U.raise (fun _ R _ X C=>K.load V H T O P W R X C)
  exact fit_zero (G i).model (by omega)

theorem base (H:Feasible 3 1 n z) (T:Tint 3 1 0 z f) (Q:¬Scaled.ConstantClass 1 0 f):
    ∃D:Quorum.Poll,Ledger 0 z f D:=by
  obtain ⟨D,G⟩:=Quorum.start H T Q
  refine ⟨D,G,?_,?_⟩
  · intro A X
    have :=G.scale.small A
    norm_num
    omega
  intro A K
  exact fit_zero G (by norm_num at K;omega)

theorem leaf (H:Feasible 3 2 n z) (T:Tint 3 2 1 z f) (L:F→Quorum.Poll):
    Rescue 0 z f L:=by
  intro i A B _ _ _ x X C y Y D _
  exact ((T.down H.lip i).diff X Y).mp (C.trans D.symm)

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
