import TorusFiveArborBranchRayScaledLean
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

theorem World.cap9 (G:World k 1 n D z f A B):
    groupSize 3 (k+2) f A≤6*3^k:=by
  have K:=G.split.count.2
  rw [pow_succ' 3 k,←mul_assoc] at K
  exact K

theorem World.less9 (G:World k 1 n D z f A B)
    (Q:groupSize 3 (k+2) f A<6*3^k):groupSize 3 (k+2) f A≤5*3^k:=by
  obtain ⟨u,U⟩:=G.mass9
  rw [U,mul_comm 6] at Q
  rw [U,mul_comm 5]
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left Q))

theorem World.share (G:World k 2 (n+1) D z f A B) (J:2<D)
    (Q:14*3^k≤groupSize 3 (k+3) f A)
    (K:groupSize 3 (k+3) f A<18*3^k→Tight k 2 D (6*3^k) z f A):
    PartialPrefix 3 (k+3) D z f A:=by
  by_cases V:∀i:F,3^(k+1)<groupSize 3 (k+2) (f ∘ put i) A
  · exact G.high Q V J
  push Not at V
  obtain ⟨i,I⟩:=V
  rw [pow_succ' 3 k] at I
  have E:=row_sum (i:=i) (k+2) f A (by decide:(0:F)≠1)
  have :=(G.down (i+1)).cap9
  have :=(G.down (i-1)).cap9
  have P:=Nat.pow_pos (by decide:0<3) (n:=k)
  change groupSize 3 (k+3) f A=_ at E
  have M:=K (by omega)
  have L:∃l:F,6*3^k≤groupSize 3 (k+2) (f ∘ put l) A:=by
    by_contra! R₁
    have :=(G.down (i+1)).less9 (R₁ _)
    have :=(G.down (i-1)).less9 (R₁ _)
    omega
  obtain ⟨l,H⟩:=L
  have D₁:3^(k+1)<groupSize 3 (k+2) (f ∘ put l) A:=by rw [pow_succ'];omega
  exact M.dominate G.good.lip G.tint J ((G.down l).nine D₁ (by omega)).share H (by omega)
end Torus.Pencil.Arbor.Depth.BranchRay.Scaled
