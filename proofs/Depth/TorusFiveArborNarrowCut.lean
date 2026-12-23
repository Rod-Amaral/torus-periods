import TorusFiveArborNarrowDown
namespace Torus.Pencil.Arbor.Depth.Narrow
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
open Torus.Pencil.Arbor.Depth.Tangent
open Torus.Pencil.Arbor.Depth.Cluster

omit [Fact p.Prime] in
theorem floor (P:0<p) (V:p*x≤p*y+e) : x≤y+e/p:=by
  have B:p*(x-y)≤e:=by rw [Nat.mul_sub];omega
  have C:x-y≤e/p:=(Nat.le_div_iff_mul_le P).mpr (by rw [mul_comm];exact B)
  omega

theorem rowLaw (H:Feasible p 3 n z) (K:Prefix p 3 2 z) (D:Need p 2 z)
    (Q:Prefix p 2 2 (child z i)) (X:x<p^2):
    let w:=Torus.Tree.cut p 2 (child z i)
    let e:=cross 2 2 (1:F) z i 0/p
    load 2 1 (1:F) w x+e≤p ∧ (p-1)*p≤useU p 2 w x+(load 2 1 (1:F) w x+e):=by
  let w:=Torus.Tree.cut p 2 (child z i)
  have L:Lip p (child z i):=Lip.sub H.lip i
  have V:=quiet_prefix L Q
  have G:=D _ (put_lt i X)
  have M:=load_any (d:=2) H.free (put_lt i X) (one_ne_zero:(1:F)≠0)
  have P₀:0<p:=(prime p).pos
  have A:useU p 3 z (put i x)=0:=by
    unfold useU
    rw [scale H.lip (K.lower (by decide:1≤2)) i X]
    rw [sum_eq_zero (fun r R=>V x X r R),mul_zero]
  have B:(∑r∈units p,load 3 1 r z (put i x))=p*useU p 2 w x:=by
    rw [scale H.lip K i X]
    apply congrArg (p*·)
    exact sum_congr rfl fun r _=>shift_load L V 0 r X
  have C:load 3 2 (1:F) z (put i x)=cross 2 2 (1:F) z i 0+p*load 2 1 (1:F) w x:=by
    rw [load_step H.lip,identical_cross H.lip (Q x X 0 (Nat.pow_pos P₀)),shift_load L V 1 _ X]
  rw [A,zero_add,B,C,sq,mul_left_comm (p-1),add_comm (cross _ _ _ _ _ _),←add_assoc,←mul_add] at G
  rw [C,sq,add_comm] at M
  constructor
  · apply Nat.le_of_mul_le_mul_left _ P₀
    rw [mul_add]
    exact (Nat.add_le_add_left (Nat.mul_div_le _ _) _).trans M
  rw [←add_assoc]
  exact floor P₀ G

end Torus.Pencil.Arbor.Depth.Narrow
