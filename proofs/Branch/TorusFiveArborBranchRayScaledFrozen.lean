import TorusFiveArborBranchRayScaledClass
namespace Torus.Pencil.Arbor.Depth.BranchRay.Scaled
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
open Torus.Pencil.Arbor.Depth.Reserve

theorem full_split (L:Lip 3 z) (T:Tint 3 (k+t+1) t z f)
    (V:Binary (k+t+1) f A B) (N:A≠B) (Q:¬ConstantClass (k+t+1) t f):
    Split k A t f:=by
  induction t generalizing z f with
  | zero=>exact split_leaf L T V N Q
  | succ t ih=>
    intro i
    exact ih (Lip.sub L i) (T.down L i) (V.down i) (fun W=>Q (W.up (i:=i)))

theorem Split.to_mixed (M:Split 0 A t f):Mixed A t f:=by
  induction t generalizing f with
  | zero=>
    rw [Split] at M
    norm_num at M
    rw [Mixed]
    omega
  | succ t ih=>exact fun i=>ih (M.down i)

theorem constant729 (H:Feasible 3 6 14 z) (T:Tint 3 6 t z f)
    (V:Binary 6 f A B) (N:A≠B) (L:3≤t) (U:t≤5):
    ConstantClass 6 t f:=by
  by_contra Q
  interval_cases t
  · exact fourth729 H T V N (full_split (k:=2) H.lip T V N Q)
  · exact fifth729 H T V N (full_split (k:=1) H.lip T V N Q)
  exact mixed729 H T V N (full_split (k:=0) H.lip T V N Q).to_mixed

theorem frozen729 (H:Feasible 3 6 14 z) (T:Tint 3 6 t z f)
    (V:Binary 6 f A B) (N:A≠B) (L:3≤t) (U:t≤5):
    ∃x:ℕ,x<729 ∧ ∀y:ℕ,y<729→(3:ℤ)^t∣(y:ℤ)-x→(3:ℤ)^(t+1)∣z y-z x:=by
  obtain ⟨x,X,P⟩:=constant729 H T V N L U
  exact ⟨x,X,fun y Y K=>(T.diff X Y).mp (P y Y K).symm⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Scaled
