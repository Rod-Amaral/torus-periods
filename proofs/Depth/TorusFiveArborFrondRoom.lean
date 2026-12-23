import TorusFiveArborFrondNinth
import TorusFiveArborBarrierRate
import TorusFiveArborBarrierCount
namespace Torus.Pencil.Arbor.Depth.Frond
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t u m j q r e v w D K c : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h A B C : F} {f:ℕ → F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Chain.Divide Torus.Chain.Canopy.Jump Torus.Chain.Canopy.Energy
variable {U:Finset ℕ}

open Torus.Pencil.Arbor.Depth.Fringe
local notation "Trial" => Torus.Pencil.Arbor.Depth.Fringe.Stage

theorem neighbors (W:2*(a+2)+c≤heightIndex 3 (a+2)) (G:Trial a D c (t+1) z f)
    (N:Alone (a+t+2) D z f B) (M:Moves 3 (a+t+3) f)
    (V:Typical (a+t+2) D (t+1) z f A B)
    (I:l≠i) (X:Present 3 (a+t+2) (f ∘ put i) B):
    5*3^(a+t+2)≤6*groupSize 3 (a+t+2) (f ∘ put l) A:=by
  have H:=rare G W N M
  have K:=varying H X
  by_cases J:Present 3 (a+t+2) (f ∘ put l) B
  · have R:=rare (descend G I.symm K) W (B:=B) (fun C Y=>N C (Y.up G.good)) (varying H J)
    have E:=two_sum (m:=a+t+2) (f:=f ∘ put l) (A:=A) (B:=B)
      (fun x X Y=>(V.2 _ (put_lt l X) Y).1)
    omega
  apply heavy
  intro u U
  by_contra Z
  exact J ⟨u,U,(V.2 _ (put_lt l U) Z).1⟩

theorem light (W:2*(a+2)+c≤heightIndex 3 (a+2)) (G:Trial a D c (t+1) z f)
    (N:Alone (a+t+2) D z f B) (M:Moves 3 (a+t+3) f) (i:F):
    Gentle (a+t+1) (t+1) (child z i) (f ∘ put i) B:=by
  intro x X C r R
  obtain ⟨A,U⟩:=main G W N
  have V:A≠B:=by
    rintro rfl
    obtain ⟨u,Y,v,Z,L⟩:=M
    exact L ((U.frozen u Y).trans (U.frozen v Z).symm)
  let l:=i+(A-B)/r
  have I:l≠i:=by simpa only [l,ne_eq,add_eq_left] using div_ne_zero (sub_ne_zero.mpr V) R
  have K:A-B=r*(l-i):=by simp [l,mul_div_cancel₀ _ R]
  have E:=neighbors W G N M U I ⟨x,X,C⟩
  have P:=Density.member I K f (a+t+2)
  have J:=Density.below G.tint X (i:=i) (A:=B) C r
  have L:=load_any (d:=t+1) G.good.free (put_lt i X) R
  rw [load_step G.good.lip] at L
  change cross (a+t+2) (t+1) r z i x+3*load (a+t+2) (t+1) r (child z i) x≤3^(a+t+2) at L
  change Density.outside (a+t+2) f i B r≤cross (a+t+2) (t+1) r z i x at J
  change 6*load (a+t+2) (t+1) r (child z i) x≤3^(a+t+1)
  rw [pow_succ'] at E L
  omega

end Torus.Pencil.Arbor.Depth.Frond
