import TorusFiveArborBranchRaySplit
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

def row (m:ℕ) (f:ℕ→F) (A i:F):ℕ:=groupSize 3 (m+1) (f ∘ put i) A
def residual (m a u:ℕ):ℕ:=if 3*a≤u then 3^m-a else 0
def other (m:ℕ) (f:ℕ→F) (A i l:F):ℕ:=row m f A i-weight m f A i l

theorem fan_limit (H:Feasible 3 (m+2) n z)
    (T:Tint 3 (m+2) (t+1) z f) (V:Binary (m+2) f A B) (N:A≠B)
    (Z:PartialPrefix 3 m (t+2) (child (child z i) l) (g ∘ put l) A)
    (X:x<3^m) (C:f (put i (put l x))=A) (I:g (put l x)=A) (R:r≠0)
    (K:o≠i) (E:B-A=r*(o-i))
    (M:∀j:F,j≠i→∃y<3^(m+1),f (put j y)=B):
    (fan m (t+1) r (child z i) l x).card≤
      residual m (groupSize 3 m (g ∘ put l) A) (row m f A o):=by
  by_cases L:0<(fan m (t+1) r (child z i) l x).card
  · have P:=fan_cost H T V N Z X C I R K E L
    have Q:Sector.Shield 3 (m+2) (t+1) (t+2) z f A:=by intro d J W;omega
    have W:=Q.down H T (Visible.of_common N M)
    have D₁:=fan_small W (Lip.sub H.lip i) Z (Nat.lt_succ_self t) (Nat.lt_succ_self _) X C I R
    rw [residual,row,ite_eq_left P]
    simp only [Nat.succ_eq_add_one] at D₁
    omega
  omega

theorem total_charge (H:Feasible 3 (m+2) n z)
    (T:Tint 3 (m+2) (t+1) z f) (V:Binary (m+2) f A B) (N:A≠B)
    (Z:PartialPrefix 3 m (t+2) (child (child z i) l) (g ∘ put l) A)
    (X:x<3^m) (C:f (put i (put l x))=A) (I:g (put l x)=A)
    (M:∀j:F,j≠i→∃y<3^(m+1),f (put j y)=B) (b:ℕ):
    other m f A i l + 3*Duet.late m b (t+2) (child (child z i) l) x≤
      Duet.late (m+1) b (t+2) (child z i) (put l x)+
      residual m (groupSize 3 m (g ∘ put l) A) (row m f A (i+(B-A)))+
      residual m (groupSize 3 m (g ∘ put l) A) (row m f A (i-(B-A))):=by
  have P:=sub_ne_zero.mpr N.symm
  have F₁:=fan_limit (o:=i+(B-A)) H T V N Z X C I (by decide:(1:F)≠0) (by simp [P]) (by simp) M
  have F₂:=fan_limit (o:=i-(B-A)) H T V N Z X C I (by decide:(2:F)≠0) (by simp [P])
    (by rw [show (2:F)= -1 by decide];ring) M
  have Y:=decompose (T.down H.lip i) (i:=l) X C b
  rw [Duet.late_step (Lip.sub H.lip i)]
  unfold other row weight at *
  omega
end Torus.Pencil.Arbor.Depth.BranchRay
