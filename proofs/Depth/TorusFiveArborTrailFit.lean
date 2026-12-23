import TorusFiveArborTrailBest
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

def Fit (k t D:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  Scaled.Tight k t D (groupSize 3 (k+t+1) f A/3+1) z f A

theorem Fit.pass (L:Fit k (t+1) D z f A) (G:World k (t+1) n D z f A B)
    (I:MaxRow (k+t+1) f A i):
    Fit k t D (child z i) (f ∘ put i) A:=by
  unfold Fit at L ⊢
  have K:=I.range.1
  apply L.down G _ _ i
  · rw [←add_assoc k t 1]
    omega
  intro l
  have:=I l
  omega

theorem merge (L:Fit k (t+1) D z f A) (G:World k (t+1) n D z f A B)
    (M:3^(k+t+2)<2*groupSize 3 (k+t+2) f A)
    (J:t+1<D)
    (U:∀l:F,MaxRow (k+t+1) f A l→PartialPrefix 3 (k+t+1) D (child z l) (f ∘ put l) A):
    PartialPrefix 3 (k+t+2) D z f A:=by
  obtain ⟨i,I⟩:=max_row (k+t+1) f A
  have O:k+t+1+1=k+t+2:=by omega
  by_cases K:groupSize 3 (k+t+2) f A<3*groupSize 3 (k+t+1) (f ∘ put i) A
  · unfold Fit at L
    exact L.dominate G.good.lip G.tint J (U _ I) (by rw [←add_assoc k t 1,O];omega)
      (Nat.succ_pos _)
  have V (l:F):MaxRow (k+t+1) f A l:=I.equal (by rw [O];omega) l
  have P:3^(k+t+1)<groupSize 3 (k+t+2) f A:=by rw [pow_succ'] at M;omega
  have R:3^(k+(t+1))<groupSize 3 (k+(t+1)+1) f A:=P
  exact Sector.assemble (G.shelter R).shield G.good.lip G.tint
    (fun l _ _ _=>(V l).high M) (fun l=>U l (V l)) J

end Torus.Pencil.Arbor.Depth.Trail
