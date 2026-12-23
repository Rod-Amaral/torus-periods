import TorusFiveArborAnchorPairSame
import TorusFiveArborGroupThree
namespace Torus.Pencil.Arbor.Depth.AnchorPair
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t m j q r e : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h ρ σ A B : F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
variable {c s t₀ r₀ e₀ L R C D G V W X Y Z : F}
open Torus.Chain.Canopy Torus.Chain.Canopy.Last
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Orders
variable {α β γ ξ η δ : F}

variable {u v w : Place}

def Tie (z:ℕ→ℤ) (u v:Place) (k:ℕ) := (3:ℤ)^k∣z (v.atX 0)-z (u.atX 0)

theorem Tie.next (T:Tie z u v k) (E:v.atD z k=u.atD z k) :
    Tie z u v (k+1) := equal_tint T E

theorem Tie.bridge (P:Tie z u w k) (Q:Tie z v w k) : Tie z u v k := by
  have E:=dvd_sub P Q
  rw [sub_sub_sub_cancel_left] at E
  exact E

theorem Tie.real (P:Tie z u v k) (A:Fixed z u a) (B:Fixed z v b)
    (D:k≤a) (E:k≤b) (M:x<27) (N:y<27) :
    (3:ℤ)^k ∣ z (v.atX y)-z (u.atX x) := by
  have Q:=dvd_sub (dvd_add ((pow_dvd_pow _ E).trans (B _ N)) P)
    ((pow_dvd_pow _ D).trans (A _ M))
  rw [sub_add_sub_cancel,sub_sub_sub_cancel_right] at Q
  exact Q

theorem pay (J:Across u v j s) (P:Tie z u v (j+d)) (A:Fixed z u a) (B:Fixed z v b)
    (D:j+d<a) (E:j+d<b) (M:x<27)
    (R:v.atD z (j+d)-u.atD z (j+d)=ρ*s) :
    rate z d ρ u x v = 27*3^j := by
  have L:j<6:=by have:=J.lt;omega
  unfold rate
  rw [show 27*3^j=∑_∈range 27,3^j by simp]
  apply sum_congr rfl
  intro y Y₀
  have N:=mem_range.mp Y₀
  have V:=J.shift x y
  rw [wt_exact _ _ L (V.exact J.ne)]
  obtain ⟨c,C,H⟩:=V
  exact ite_eq_left (tint_match (P.real A B D.le E.le M N) C
    (by rw [A.digit M D,B.digit N E,H,R]))

end

end Torus.Pencil.Arbor.Depth.AnchorPair
