import TorusFiveArborBranchRayCharge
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
open Torus.PrimeBudget

theorem envelope (H:Feasible 3 (m+2) n z) (J:n=m+2+(b+(t+2)+1)) (P:0<m)
    (T:Tint 3 (m+2) (t+1) z f) (V:Binary (m+2) f A B) (N:A≠B)
    (Z:Gain m (t+2) (child (child z i) l) (g ∘ put l) A)
    (G:0<groupSize 3 m (g ∘ put l) A)
    (U:∀x<3^m,g (put l x)=A→f (put i (put l x))=A)
    (M:∀j:F,j≠i→∃y<3^(m+1),f (put j y)=B):
    row m f A (i+(B-A))+row m f A (i-(B-A))+
      9*Torus.PrimeBudget.cost 3 m (groupSize 3 m (g ∘ put l) A-1)≤
      (2*(b+1)+1)*3^(m+1) ∧
    row m f A (i+(B-A))+row m f A (i-(B-A)) + 3*other m f A i l+
      9*Torus.PrimeBudget.cost 3 m (groupSize 3 m (g ∘ put l) A-1)≤
      (2*(b+1)+1)*3^(m+1)+
      3*residual m (groupSize 3 m (g ∘ put l) A) (row m f A (i+(B-A)))+
      3*residual m (groupSize 3 m (g ∘ put l) A) (row m f A (i-(B-A))):=by
  obtain ⟨x,X,C,K⟩:=Canopy.pressure (Lip.sub (Lip.sub H.lip i) l) Z G b
  have E:=U _ X C
  have W:=late_limit (b:=b) (D:=t+2) H J (put_lt i (put_lt l X))
  have D₁:=late_charge H.lip (agree_digit T A) (i:=i) (put_lt l X) E b
  rw [show t+1+1=t+2 by omega] at D₁
  rw [row_sum (i:=i) (m+1) f A (Ne.symm (sub_ne_zero.mpr N.symm))] at D₁
  constructor
  · have F₁:=late_ge (Lip.sub H.lip i) l m x b (t+2)
    unfold row
    omega
  cases m with
  | zero=>omega
  | succ m=>
    have Q:=total_charge H T V N Z.share X E C M b
    unfold row at *
    omega
end Torus.Pencil.Arbor.Depth.BranchRay
