import TorusFiveArborNarrowDescend
import TorusFiveArborBarrierShut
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

theorem Guard.isolate (H:Feasible p (m+1) n z) (K:Prefix p (m+1) m z)
    (X:x<p^m) (Y:y<p^m) (G₀:Guard p m z x)
    (E:paint p m z y β=paint p m z x 0):y=x:=by
  induction m generalizing z x y with
  | zero=>rw [pow_zero] at X Y;omega
  | succ m ih=>
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    obtain ⟨l,v,V,rfl⟩:=breakdown Y
    by_cases J:l=i
    · subst l
      rw [paint_put,paint_put] at E
      exact congrArg (put i) (ih ((H.raise_height (Nat.le_succ n)).restrict i) (K.down H.lip i)
        U V (G₀.down H K U) E)
    exact (G₀.outer J V β (equal_tint (K _ (slot_lt (put_lt i U) _) _
      (slot_lt (put_lt l V) _)) E)).elim

theorem isolated (O:2<p) (H:Feasible p (m+2) (2*(m+2)+1) z)
    (K:Prefix p (m+2) (m+1) z) (X:x<p^(m+1))
    (Q:¬Active (paint p (m+1) z x)) (Y:y<p^(m+1))
    (E:paint p (m+1) z y β=paint p (m+1) z x α):y=x:=by
  have B:=guard O H X (fullGroup O H K X Q)
  exact B.isolate H K X Y (E.trans (Classical.byContradiction fun V=>Q ⟨α,0,V⟩))

theorem few_single (O:2<p) (H:Feasible p (m+2) (2*(m+2)+1) z)
    (K:Prefix p (m+2) (m+1) z):
    (singles p (m+1) z).card≤p:=by
  apply le_trans _ (show (univ:Finset F).card≤p by simp [ZMod.card])
  apply card_le_card_of_injOn (fun x=>paint p (m+1) z x 0) (fun _ _=>mem_univ _)
  intro x X y Y E
  obtain ⟨U,Q⟩:=mem_filter.mp Y
  exact isolated O H K (mem_range.mp U) Q (mem_range.mp (mem_filter.mp X).1) E

end Torus.Pencil.Arbor.Depth.Narrow
