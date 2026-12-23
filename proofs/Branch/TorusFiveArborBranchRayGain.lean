import TorusFiveArborBranchRayCompose
namespace Torus.Pencil.Arbor.Depth.BranchRay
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

structure Shelter (m t D:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F) : Prop where
  shield:Sector.Shield 3 (m+1) t D z f A
  openAt:OpenLevels 3 m t D z f A
  rich:0<t→Rich (m+1) t D z f A

theorem Shelter.root (m t:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):
    Shelter m t (t+1) z f A:=by
  constructor
  · intro d J W;omega
  · intro d J W;omega
  intro _ d J W;omega

theorem Shelter.down (M:Shelter (k+t+1) (t+1) D z f A)
    (H:Feasible 3 (k+t+2) n z) (T:Tint 3 (k+t+2) (t+1) z f)
    (G:∀l:F,Cover k A t (f ∘ put l)) (V:Binary (k+t+2) f A B)
    (N:A≠B) (i:F):
    Shelter (k+t) t D (child z i) (f ∘ put i) A:=by
  constructor
  · apply M.shield.down H T
    apply Visible.of_common N
    intro l _
    obtain ⟨y,Y,C⟩:=(G l).other
    exact ⟨y,Y,((V.down l) _ Y).resolve_left C⟩
  · obtain ⟨y,Y,C⟩:=(G (i+1)).other
    exact M.openAt.step H T ⟨i+1,by simp,y,Y,C⟩
  intro U
  cases t with
  | zero=>omega
  | succ t=>
    apply (M.rich (by omega)).down H T N (G i).2.1
    intro l _ j
    exact ((G l).down j).complement ((V.down l).down j) N

theorem Cover.gain (G:Cover k A t f) (M:Shelter (k+t) t D z f A)
    (H:Feasible 3 (k+t+1) n z) (T:Tint 3 (k+t+1) t z f)
    (V:Binary (k+t+1) f A B) (N:A≠B) (J:t<D):
    Gain (k+t+1) D z f A:=by
  induction t generalizing n z f with
  | zero=>exact bottom M.shield M.openAt H T G J
  | succ t ih=>
    have h:=H.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    apply compose (M.rich (by omega)) H.lip T J G
    intro i
    exact ih (G.down i) (M.down H T G.1 V N i) (H.restrict i) (T.down H.lip i)
      (V.down i) (by omega)

theorem covered (H:Feasible 3 (k+t+2) n z) (T:Tint 3 (k+t+2) (t+1) z f)
    (G:∀l:F,Cover k A t (f ∘ put l)) (V:Binary (k+t+2) f A B) (N:A≠B):
    Gain (k+t+2) (t+2) z f A:=by
  have h:=H.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  refine ⟨agree_digit T A,?_⟩
  intro i
  have M:=Shelter.root (k+t+1) (t+1) z f A
  exact (G i).gain (M.down H T G V N i) (H.restrict i) (T.down H.lip i)
    (V.down i) N (by omega)
end Torus.Pencil.Arbor.Depth.BranchRay
