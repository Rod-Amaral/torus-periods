import TorusFiveArborBranchRayScaledShare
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

theorem price9 (G:World (k+1) 1 (k+1+2+(b+D+1)) D z f A B)
    (Q:5*3^(k+1)≤groupSize 3 (k+1+2) f A) (J:1<D):
    ∃x<3^(k+1+2),f x=A ∧
      3*(groupSize 3 (k+1+2) f A+3^(k+1))+2*(k+1)*3^(k+1+2)+penalty k*3^(k+2)
      ≤3*need (k+1+2) b D z x:=by
  obtain ⟨a,E⟩:=G.mass9
  have K:=G.cap9
  have P:=Nat.pow_pos (by decide:0<3) (n:=k+1)
  have V:3^(k+1+1)<groupSize 3 (k+1+2) f A:=by rw [pow_succ' 3 (k+1)];omega
  rw [E,mul_comm 5] at Q
  rw [E,mul_comm 6] at K
  have N:=Nat.le_of_mul_le_mul_left Q P
  have M:=Nat.le_of_mul_le_mul_left K P
  obtain ⟨x,X,C,Y⟩:=bill (k:=k) (t:=2) G.good (G.nine V J)
    (Canopy.blocks (k:=k+1) G.good.lip G.tint A) E (by omega)
  refine ⟨x,X,C,?_⟩
  have L:Torus.PrimeBudget.cost 3 2 (a-1)=a+1:=by
    rcases (show a=5 ∨ a=6 by omega) with rfl|rfl <;> decide
  rw [L,mul_add,mul_one,←E] at Y
  exact Y

theorem price (G:World (k+1) 2 (k+1+2+(b+D+1)+1) D z f A B)
    (Q:14*3^(k+1)≤groupSize 3 (k+1+3) f A)
    (L:PartialPrefix 3 (k+1+3) D z f A) (J:2<D):
    ∃x<3^(k+1+3),f x=A ∧
      27*3^(k+1) + 2*(k+1)*3^(k+1+2)+penalty k*3^(k+2)
      ≤need (k+1+3) b D z x:=by
  obtain ⟨i,I⟩:=G.large Q
  obtain ⟨x,X,C,Y⟩:=price9 (G.down i) I (by omega)
  have U:=late_charge (m:=k+1+2) G.good.lip L (i:=i) X C b
  have W:=spare_step G.good.lip i (k+1+2) b D x
  refine ⟨put i x,put_lt i X,C,?_⟩
  unfold need at *
  rw [show k+1+2+1=k+1+3 by omega] at U W
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Scaled
