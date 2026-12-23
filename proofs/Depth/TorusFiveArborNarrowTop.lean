import TorusFiveArborNarrowLift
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

theorem fullGroup (O:2<p) (H:Feasible p (m+2) (2*(m+2)+1) z)
    (K:Prefix p (m+2) (m+1) z) (X:x<p^(m+1))
    (Q:¬Active (paint p (m+1) z x)):complete p (m+1) z x:=by
  have E:=propagate H K (fun _ X=>no_constant O H K X)
  have Y:x∈singles p (m+1) z:=mem_filter.mpr ⟨mem_range.mpr X,Q⟩
  rw [E] at Y
  exact (mem_filter.mp Y).2

theorem topArc (H:Feasible p (m+1) (2*(m+1)+1) z) (X:x<p^m)
    (W:complete p m z x) (t i:F):
    (part (Torus.Tree.shear (colorAt p m (m+1) z x) t) i).card≤2:=by
  let f:=colorAt p m (m+1) z x
  have U: ((part (Torus.Tree.shear f t) i).erase i).card≤1:=by
    apply card_le_one.mpr
    intro j J k V
    obtain ⟨N,A₀⟩:=mem_erase.mp J
    obtain ⟨M,B₀⟩:=mem_erase.mp V
    have B:=Cluster.direction W.2 N ((shear_slope N).mp (mem_part.mp A₀))
    have C:=Cluster.direction W.2 M ((shear_slope M).mp (mem_part.mp B₀))
    by_contra D
    exact B.alone H (slot_lt X _) (slot_lt X _) (slot_lt X _)
      ((slot_inj (prime p).pos x m).ne (Ne.symm D)) (.inr (by omega)) ⟨m,by omega,C⟩
  rw [card_erase_of_mem (mem_part.mpr rfl)] at U
  change (part (Torus.Tree.shear f t) i).card≤2
  omega

theorem allLast (O:2<p) (H:Feasible p (m+1) (2*(m+1)+1) z) (X:x<p^m)
    (W:complete p m z x) (r:F):
    ∃α β:F, Full p m (m+1) z r (slot p m x α) (slot p m x β):=by
  let f:=colorAt p m (m+1) z x
  have C:=Torus.Tree.arc_repeats O f (topArc H X W)
  obtain ⟨i,I⟩:=card_pos.mp (by omega:0<(Torus.Tree.repeated f).card)
  have J:(part f i).card=2:=(mem_filter.mp I).2
  by_cases R:r=0
  · subst r
    obtain ⟨j,L,h,M,D⟩:=one_lt_card.mp (by omega:1<(part f i).card)
    refine ⟨h,j,Cluster.direction W.2 D ?_⟩
    change slope f h j=0
    simp [slope,mem_part.mp L,mem_part.mp M]
  have A₀:Torus.Tree.Active f:=by
    by_contra V
    have Z:part f i=univ:=eq_univ_of_forall (fun j=>mem_part.mpr
      (Classical.byContradiction fun N=>V ⟨j,i,N⟩))
    rw [Z,card_univ,ZMod.card] at J
    omega
  obtain ⟨a,b,B₀,Q⟩:=all_slopes A₀ (distinct H X W.2) R
  exact ⟨a,b,Cluster.direction W.2 (fun N=>(mem_filter.mp B₀).2 (N ▸ rfl)) Q⟩

end Torus.Pencil.Arbor.Depth.Narrow
