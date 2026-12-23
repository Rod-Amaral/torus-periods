import TorusFiveArborNarrowCut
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

theorem mustSplit (O:2<p) (H:Feasible p 3 n z) (K:Prefix p 3 2 z) (D:Need p 2 z)
    (i:F):¬Prefix p 2 2 (child z i):=by
  intro Q
  let w:=Torus.Tree.cut p 2 (child z i)
  let e:=cross 2 2 (1:F) z i 0/p
  have P₀:0<p:=(prime p).pos
  have L:Lip p (child z i):=Lip.sub H.lip i
  have V:=quiet_prefix L Q
  have G:Feasible p 2 (n+1) w:=((H.raise_height (by omega:n≤n+3)).restrict i).cut V
  have W (x:ℕ) (X:x<p^2):load 2 1 (1:F) w x+e≤p ∧
      (p-1)*p≤useU p 2 w x+(load 2 1 (1:F) w x+e):=rowLaw H K D Q X
  have R:Torus.Tree.Budget p (0+2) e w:=by
    refine ⟨⟨G.lip,by simp,?_,?_⟩,?_,?_⟩
    · intro x X r R
      rw [ite_eq_left R]
      exact limited G.free x X r R
    · intro x X
      rw [units_card,show 0+2-1=1 by decide,pow_one]
      exact (W x X).2.trans (Nat.add_le_add_left (W x X).1 _)
    · intro x X
      simpa only [Nat.reduceAdd,Nat.reduceSub,pow_zero,mul_one,pow_one] using (W x X).1
    · intro x X
      simpa only [Nat.reduceAdd,Nat.reduceSub,pow_zero,mul_one,pow_one] using (W x X).2
  obtain ⟨j,l,N⟩:=Torus.Tree.first_active O R
  have X (i:F):i.val<p^2:=(ZMod.val_lt i).trans_le (Nat.le_self_pow (by decide) _)
  have Z:=Q l.val (X l) j.val (X j)
  rw [cut_diff L V (X l) (X j),sq] at Z
  apply N
  change (w j.val:F)=(w l.val:F)
  rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd,←neg_sub,dvd_neg]
  exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr P₀.ne')).mp Z

end Torus.Pencil.Arbor.Depth.Narrow
