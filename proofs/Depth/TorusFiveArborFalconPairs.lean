import TorusFiveArborFalconAssign
import TorusFiveArborBarrierShut
namespace Torus.Pencil.Arbor.Depth.Falcon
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

noncomputable section
open Torus.Pencil.Arbor.Depth.Horizon

theorem needs (H:Feasible p (m+1) n z) (K:Prefix p (m+1) m z)
    (X:x<p^m) (Q:¬Good p m m z x) (Y:A∈palette (paint p m z) x) :
    #{β:F|paint p m z x β=A} ≤ #(pins m (paint p m z) x A) + 1 := by
  obtain ⟨α,_,rfl⟩:=mem_image.mp Y
  let V:= univ.filter (fun β=>paint p m z x β=paint p m z x α)
  let W:= pins m (paint p m z) x (paint p m z x α)
  have Z:α∈V:=mem_filter.mpr ⟨mem_univ _,rfl⟩
  have E (β:F) (B:β∈V.erase α) :
      ∃e∈W,Full p m (m-e.1) z e.2 (slot p m x α) (slot p m x β) :=
    assign H K X Q (mem_erase.mp B).1 (mem_filter.mp (mem_erase.mp B).2).2
  choose! f R D using E
  have L : #(V.erase α) ≤ #W := by
    apply card_le_card_of_injOn f (fun _ B=>R _ B)
    intro β B γ G I
    by_contra N
    have B₀:=D β B
    have J:=R β B
    rw [I] at B₀ J
    have T:(f γ).2≠0:=(mem_filter.mp J).2.1
    exact separate H X T N B₀ (D γ G) rfl
  change #V ≤ #W+1
  rw [card_erase_of_mem Z] at L
  omega

theorem forced (H:Feasible p (m+1) n z) (K:Prefix p (m+1) m z)
    (X:x<p^m) (B:openGroup m (paint p m z) 0 x) : Good p m m z x := by
  by_contra Q
  have D:=sum_le_sum (s:=palette (paint p m z) x) (fun _ Y=>needs H K X Q Y)
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem
    (by exact fun α _=>mem_image_of_mem _ (mem_univ α)),card_univ,ZMod.card,
    sum_add_distrib,sum_const,smul_eq_mul,mul_one] at D
  unfold openGroup usage at B
  omega

end

end Torus.Pencil.Arbor.Depth.Falcon
