import TorusFiveArborFrondThird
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

theorem preserve (H:Feasible 3 (m+2) n z)
    (P:PartialPrefix 3 (m+2) (d+1) z f B)
    (I:l≠i) (V:Present 3 (m+1) (f ∘ put l) B)
    (T:Typical m (d+1) t (child z i) (f ∘ put i) A B) (U:B≠A):
    PartialPrefix 3 (m+1) (d+1) (child z i) (f ∘ put i) B:=by
  obtain ⟨u,W,C⟩:=V
  have E (w:ℕ) (Z:w<3^(m+1)) (R:f (put i w)=B):
      (3:ℤ)^(d+1+1)∣z (put l u)-z (put i w):=by
    exact Filled.extra H (T.2 w Z (fun J=>U (R.symm.trans J))).2 I W
      (P _ (put_lt i Z) R _ (put_lt l W) C)
  intro x X M y Y N
  have Q:=dvd_sub (E _ X M) (E _ Y N)
  rw [sub_sub_sub_cancel_left,dy H.lip,pow_succ'] at Q
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp Q

theorem Typical.frozen {t:ℕ} (V:Typical m D t z f B B):Solid 3 (m+1) f B:=by
  intro u U
  by_contra C
  exact C (V.2 _ U C).1

theorem Typical.either {t:ℕ} (V:Typical m D t z f A B)
    (X:x<3^(m+1)):f x=A ∨ f x=B:=or_iff_not_imp_left.mpr fun M=>(V.2 _ X M).1

end Torus.Pencil.Arbor.Depth.Frond
