import TorusFiveArborBranchRayFernLevel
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


def Ready (a:ℕ):Prop:=∀{z:ℕ→ℤ} {n:ℕ} {f:ℕ→F},
  Feasible 3 (a+1) n z → Tint 3 (a+1) a z f → OpenTips a f →
    ∃D:Quorum.Poll,Ledger a z f D

theorem Ready.rows (P:Ready a) (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) (a+1) z f)
    (Q:OpenTips (a+1) f):∃L:F→Quorum.Poll,Rows a z f L:=by
  have K:=H.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  choose L G using fun i:F=>P (H.restrict i) (T.down H.lip i) (Q.down i)
  exact ⟨L,G⟩

theorem Ready.up (P:Ready a) (V:∀{z:ℕ→ℤ} {n:ℕ} {f:ℕ→F} {L:F→Quorum.Poll},
    Feasible 3 (a+2) n z → Tint 3 (a+2) (a+1) z f → OpenTips (a+1) f →
    Rows a z f L → ∀i A B:F,A≠B → (L i).win A=3^a → 0<(merge L).win B →
    ¬Binary (a+1) (f ∘ put i) A B → Fit a (a+1) (child z i) (f ∘ put i) A):Ready (a+1):=by
  intro z n f H T Q
  obtain ⟨L,G⟩:=P.rows H T Q
  refine ⟨_,G.up H T ?_⟩
  intro i A B O J W
  by_cases U:Binary (a+1) (f ∘ put i) A B
  · have K:=H.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    exact binary (H.restrict i) (T.down H.lip i) (Q.down i) U O
  exact V H T Q G i A B O J W U

theorem trio:Ready 0:=fun H T Q=>base H T Q

theorem nine:Ready 1:=trio.up (fun H T _ _ i A B O X V _=>leaf H T _ i A B O X V)

theorem Rows.uniform (G:Rows a z f L) (X:(L i).win A=3^a):
    groupSize 3 (a+1) (f ∘ put i) A=2*3^a:=by
  rw [(G i).model.count,X,(G i).model.scale.one X,two_mul]

theorem board:Ready 2:=by
  apply nine.up
  intro z n f L H T Q G i A B O J W U
  have K:=H.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have D:=G.uniform J
  have E:PartialPrefix 3 2 3 (child z i) (f ∘ put i) A:=by
    apply (Q.down i).nine (H.restrict i) (T.down H.lip i) (by norm_num at D;omega)
    intro r R x X C
    have :=G.exposure H T O J W U R X C
    norm_num at this ⊢
    omega
  exact fun _ X C _ Y P _=>E _ X C _ Y P

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
