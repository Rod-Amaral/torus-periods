import TorusFiveArborTangentTriple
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

theorem toRay (H:Feasible p (m+2) n z) (K:Prefix p (m+2) (m+1) z)
    (X:x<p^m) (N:ρ≠0)
    (E:Full p (m+1) (m+1) z ρ (slot p (m+1) (put i x) α) (slot p (m+1) (put i x) β)):
    ρ∈rays (layout m (paint p (m+1) z)) i (paint p (m+1) z (put i x) α):=by
  refine mem_rays.mpr ⟨N,present X (sprig _ i) α,?_⟩
  intro l L W
  obtain ⟨y,Y,γ,Q⟩:=mem_colors.mp W
  have P₁:0<m+1:=by omega
  have V:=(Shift.put_diff i l x y).slots P₁ α γ
  have R:=sub_ne_zero.mpr L
  have I:slot p (m+1) (put l y) γ ≠ slot p (m+1) (put i x) β:=by
    intro I
    have D:=(V.exact R).2
    rw [I] at D
    exact D ((pow_dvd_pow _ (by omega:0+1≤m+1)).trans E.1.1)
  apply E.alone H (slot_lt (put_lt i X) _) (slot_lt (put_lt i X) _)
    (slot_lt (put_lt l Y) _) I (.inl N)
  apply V.meets R (by omega)
  · rw [zero_add]
    exact K _ (slot_lt (put_lt i X) _) _ (slot_lt (put_lt l Y) _)
  rw [zero_add]
  exact Q

theorem privatePair (H:Feasible p (m+2) n z) (K:Prefix p (m+2) (m+1) z)
    (X:x<p^m) (U:¬Blocked m (sprig (paint p (m+1) z) i) x)
    (M:¬Good p (m+1) (m+1) z (put i x))
    (N:β≠α) (V:paint p (m+1) z (put i x) β=paint p (m+1) z (put i x) α):
    ∃r∈rays (layout m (paint p (m+1) z)) i (paint p (m+1) z (put i x) α),
      Full p (m+1) (m+1) z r (slot p (m+1) (put i x) α) (slot p (m+1) (put i x) β):=by
  rw [Three.branch_eq] at U
  rw [paint_put,paint_put] at V
  have D:=stable ((H.raise_height (Nat.le_succ n)).restrict i) (K.down H.lip i) X U N V
  have W:(p:ℤ)^((m+1)+(m+1))∣z (slot p (m+1) (put i x) β)-z (slot p (m+1) (put i x) α):=by
    rw [slot_put,slot_put,dy H.lip,show (m+1)+(m+1)=m+(m+1)+1 by omega,pow_succ']
    exact mul_dvd_mul_left _ D
  obtain ⟨d,J,r,_,Q⟩:=allocate (slot_exact N) W 0
  rw [show d=0 by omega,zero_add] at Q
  have R:r≠0:=by
    rintro rfl
    exact M ⟨α,β,N,beyond Q⟩
  exact ⟨r,toRay H K X R Q,Q⟩

end Torus.Pencil.Arbor.Depth.Tangent
