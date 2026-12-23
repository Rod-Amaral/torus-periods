import TorusFiveArborTrailFit
namespace Torus.Pencil.Arbor.Depth.Trail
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
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}
open Torus.Pencil.Arbor.Depth.Lens

open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.Reserve

theorem walk (G:World k (t+1) n D z f A B)
    (L:Fit k (t+1) D z f A) (M:3^(k+t+2)<2*groupSize 3 (k+t+2) f A)
    (J:t+1<D):Path k D (t+2) z f A:=by
  induction t generalizing n z f with
  | zero=>
    rw [add_zero k,pow_succ'] at M
    have V:3^(k+1)<groupSize 3 (k+2) f A:=by omega
    exact of_gain (G.nine V J)
  | succ t ih=>
    have h:=G.good.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    rw [←add_assoc k t 1] at M
    have U (l:F) (I:MaxRow (k+t+2) f A l):Path k D (t+2) (child z l) (f ∘ put l) A:=
      ih (G.down l) (L.pass G I) (I.high M) (by omega)
    obtain ⟨i,I⟩:=max_row (k+t+2) f A
    refine ⟨?_,i,I.range.1,I.range.2,U i I⟩
    exact merge L G M J (fun l W=>(U l W).share)

theorem route (H:Feasible 3 (k+t+2) n z) (T:Tint 3 (k+t+2) (t+1) z f)
    (V:Binary (k+t+2) f A B) (N:A≠B) (S:Split k A (t+1) f)
    (M:3^(k+t+2)<2*groupSize 3 (k+t+2) f A):
    Path k (t+2) (t+2) z f A:=
  walk (world H T V N S) (fun d R W=>by omega) M (by omega)

end Torus.Pencil.Arbor.Depth.Trail
