import TorusFiveArborTrailMajor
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

theorem price_path (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z)
    (T:Tint 3 (k+t+1) t z f) (G:Path k (t+1) (t+1) z f A)
    (M:3^(k+t+1)<2*groupSize 3 (k+t+1) f A):
    t+min k 2≤2*c:=by
  cases k with
  | zero=>
    by_cases J:t=0
    · omega
    have I:0<c:=by
      have K:=H.index_le (by omega:1<0+t+1)
      have V:=odd_index (show 1<0+t+1 by omega) (by decide:2<3)
      omega
    have K:=plain_major H (by omega) T G M.le
    omega
  | succ k=>
    have K:=strong_major H T G M.le
    unfold penalty at K
    split at K <;> omega

theorem height (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z)
    (T:Tint 3 (k+t+1) t z f) (V:Binary (k+t+1) f A B) (N:A≠B) (S:Split k A t f):
    t+min k 2≤2*c:=by
  cases t with
  | zero=>
    by_cases J:k=0
    · omega
    have K:=H.index_le (by omega:1<k+0+1)
    have W:=odd_index (show 1<k+0+1 by omega) (by decide:2<3)
    omega
  | succ t=>
    have K:=V.total N
    have J:3^(k+(t+1)+1)%2=1:=Nat.odd_iff.mp ((by decide:Odd 3).pow)
    by_cases M:3^(k+(t+1)+1)<2*groupSize 3 (k+(t+1)+1) f A
    · exact price_path H T (route H T V N S M) M
    have L:3^(k+(t+1)+1)<2*groupSize 3 (k+(t+1)+1) f B:=by omega
    exact price_path H T (route H T V.swap N.symm (S.flip V N) L) L

end Torus.Pencil.Arbor.Depth.Trail
