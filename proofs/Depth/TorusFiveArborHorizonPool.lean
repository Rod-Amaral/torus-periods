import TorusFiveArborHorizonSlopes
import TorusFiveArborBarrierShut
namespace Torus.Pencil.Arbor.Depth.Horizon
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
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan
local notation "sprig" => Torus.Chain.Canopy.Last.branch
variable {P W : Finset (ZMod p)}
open Torus.Pencil.Arbor.Depth.Tangent
open Torus.Pencil.Arbor.Depth.Cluster

open Torus.Pencil.Arbor.Depth.Narrow
variable {v₁ v₂ v₃ : ZMod p → ZMod p}
open Torus.Chain.Canopy Torus.Compression.Pivot.Majority.Rays.Fan.Tall
open Torus.Pencil.Arbor.Depth.Harbor

def pool (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (A:ZMod p) (x:ℕ):Finset (ZMod p):=
  univ.filter (fun α=>paint p m z x α=A)

structure Table (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (A B:ZMod p):Prop where
  good:Feasible p (m+1) (2*(m+1)+1) z
  flat:Prefix p (m+1) m z
  size:5≤p
  ne:A≠B
  one:Shared m (paint p m z) A
  two:Shared m (paint p m z) B
  all:∀x<p^m,∀α:ZMod p,paint p m z x α=A ∨ paint p m z x α=B

theorem Table.swap (T:Table p m z A B):Table p m z B A:=
  ⟨T.good,T.flat,T.size,T.ne.symm,T.two,T.one,fun _ X α=>(T.all _ X α).symm⟩

theorem Table.get (T:Table p m z A B) (X:x<p^m):∃α:F,α∈pool p m z A x:=by
  obtain ⟨α,R⟩:=T.one x X
  exact ⟨α,mem_filter.mpr ⟨mem_univ _,R⟩⟩

theorem Table.first (T:Table p m z A B) (X:x<p^m) (Y:y<p^m)
    (U:α∈pool p m z A x) (V:β∈pool p m z A y):
    (p:ℤ)^(m+1)∣z (slot p m y β)-z (slot p m x α):=
  equal_tint (T.flat _ (slot_lt X _) _ (slot_lt Y _))
    ((mem_filter.mp V).2.trans (mem_filter.mp U).2.symm)

theorem Table.sum (T:Table p m z A B) (X:x<p^m):
    #(pool p m z A x)+#(pool p m z B x)=p:=by
  have E:pool p m z A x ∪ pool p m z B x=univ:=by
    ext α
    simp [pool,T.all _ X α]
  rw [←card_union_of_disjoint (by
    refine disjoint_left.mpr ?_
    intro α U V
    exact T.ne ((mem_filter.mp U).2.symm.trans (mem_filter.mp V).2)),E,card_univ,ZMod.card]

end Torus.Pencil.Arbor.Depth.Horizon
