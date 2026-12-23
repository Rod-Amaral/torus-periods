import TorusFiveArborBranchRayScaledTight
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

theorem World.low_lean (G:World k 1 n D z f A B)
    (Q:3^(k+1)<groupSize 3 (k+2) f A):Leaning k A 1 f:=by
  refine ⟨fun i=>(G.split.down i).count,?_⟩
  have E:∃i:F,groupSize 3 (k+1) (f ∘ put i) A=2*3^k:=by
    by_contra! R₁
    have H (i:F):groupSize 3 (k+1) (f ∘ put i) A=3^k:=
      Or.resolve_right (G.split.down i) (R₁ i)
    rw [sizes,sum3,H,H,H,pow_succ'] at Q
    omega
  obtain ⟨i,I⟩:=E
  exact ⟨i,by rw [Nat.add_zero,I,pow_succ'];omega⟩

theorem World.mass9 (G:World k 1 n D z f A B):
    3^k∣groupSize 3 (k+2) f A:=
  (Canopy.blocks (k:=k) (t:=1) G.good.lip G.tint A).multiple

theorem World.large (G:World k 2 (n+1) D z f A B)
    (Q:14*3^k≤groupSize 3 (k+3) f A):
    ∃i:F,5*3^k≤groupSize 3 (k+2) (f ∘ put i) A:=by
  obtain ⟨i,I,_⟩:=Canopy.fullest (k+2) f A
  refine ⟨i,?_⟩
  obtain ⟨u,U⟩:=(G.down i).mass9
  rw [U] at I ⊢
  have P:0<3^k:=by positivity
  have K:14*3^k≤3*(3^k*u):=Q.trans I
  rw [mul_comm 14,mul_left_comm] at K
  have V:=Nat.le_of_mul_le_mul_left K P
  rw [mul_comm 5]
  exact Nat.mul_le_mul_left _ (by omega)

theorem World.high (G:World k 2 (n+1) D z f A B)
    (Q:14*3^k≤groupSize 3 (k+3) f A)
    (V:∀i:F,3^(k+1)<groupSize 3 (k+2) (f ∘ put i) A)
    (J:2<D):PartialPrefix 3 (k+3) D z f A:=by
  obtain ⟨i,I⟩:=G.large Q
  have W:Leaning k A 2 f:=⟨fun l=>(G.down l).low_lean (V l),i,by
    rw [show k+1+1=k+2 by omega,pow_add 3 k 2];norm_num;omega⟩
  have P:3^(k+2)<groupSize 3 (k+3) f A:=by
    have :=Nat.pow_pos (by decide:0<3) (n:=k)
    rw [pow_add 3 k 2];norm_num;omega
  exact (W.cover.gain (G.shelter P) G.good G.tint G.binary G.ne J).share
end Torus.Pencil.Arbor.Depth.BranchRay.Scaled
