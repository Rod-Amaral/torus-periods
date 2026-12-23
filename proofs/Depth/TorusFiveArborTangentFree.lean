import TorusFiveArborTangentBinary
namespace Torus.Pencil.Arbor.Depth.Tangent
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

variable {S : ZMod p → Finset (ZMod p)} {C D : ZMod p}
variable {a₁ r₁ : ZMod p → ZMod p}
local instance : Fact (Nat.Prime 5):=⟨by decide⟩
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan
local notation "sprig" => Torus.Chain.Canopy.Last.branch
variable {P W : Finset (ZMod p)}
local notation "V5"=>ZMod 5
variable {G:ℕ→ZMod 5→ZMod 5}
variable {q₁ q₂ : ℕ→Prop}

theorem keep (H:Feasible p (m+2) n z) (K:Prefix p (m+2) (m+1) z)
    (U:¬marked m (paint p (m+1) z) i):
    hits p m (child z i)≤row m (paint p (m+1) z) (Good p (m+1) (m+1) z) i:=by
  unfold hits
  rw [←Three.branch_eq]
  apply carry
  intro x X Y
  apply Good.step H (put_lt i X) K (by omega)
  · rw [Nat.add_sub_cancel]
    exact Y.up H.lip
  exact fun M=>U ⟨x,X,M⟩

theorem collect (H:Feasible p (m+2) n z) (K:Prefix p (m+2) (m+1) z)
    (U:∀i:F,¬marked m (paint p (m+1) z) i)
    (B:∀i:F,p^m≤b*hits p m (child z i)):
    p^(m+1)≤b*hits p (m+1) z:=by
  unfold hits
  rw [by_row,mul_sum,show p^(m+1)=∑_i:F,p^m by simp [pow_succ',ZMod.card]]
  exact sum_le_sum fun i _=>(B i).trans (Nat.mul_le_mul_left b (keep H K (U i)))

theorem single (H:Feasible p (m+2) n z) (K:Prefix p (m+2) (m+1) z)
    (U:¬marked m (paint p (m+1) z) i)
    (B:p^m≤p^b*hits p m (child z i)):
    p^(m+1)≤p^(b+1)*hits p (m+1) z:=by
  rw [pow_succ',pow_succ' _ b,mul_assoc]
  exact Nat.mul_le_mul_left p (B.trans (Nat.mul_le_mul_left _ ((keep H K U).trans (only i))))

end Torus.Pencil.Arbor.Depth.Tangent
