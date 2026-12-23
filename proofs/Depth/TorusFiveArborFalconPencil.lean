import TorusFiveArborFalconLines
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

theorem across (S : F → Finset F) (A : F) (N : l ≠ i) :
    #{r : F | l ∈ onLine S (r,A-r*i)} = #(S l) := by
  have B : l-i ≠ 0 := sub_ne_zero.mpr N
  have E (c:F) : A-(c-A)/(l-i)*i+(c-A)/(l-i)*l=c := by
    field_simp
    ring
  refine card_bij' (fun r _=>A-r*i+r*l) (fun c _=>(c-A)/(l-i)) ?_ ?_ ?_ ?_
  · exact fun _ V=>mem_line.mp (mem_filter.mp V).2
  · intro c V
    apply mem_filter.mpr
    refine ⟨mem_univ _, mem_line.mpr ?_⟩
    change A-(c-A)/(l-i)*i+(c-A)/(l-i)*l ∈ S l
    rw [E]
    exact V
  · intro r _
    field_simp
    ring
  exact fun c _=>E c

theorem fanCount (Y : A ∈ S i) :
    (∑ r:F, #(onLine S (r,A-r*i))) + #(S i) = p + size S := by
  have L (l:F) : #{r:F | l ∈ onLine S (r,A-r*i)} + (if l=i then #(S i) else 0)
      = #(S l) + (if l=i then p else 0) := by
    by_cases M:l=i
    · subst l
      simp [mem_line,Y,ZMod.card,add_comm]
    simp [M,across S A M]
  have E := sum_congr (s₁:=univ) rfl (fun l _=>L l)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at E
  have D : (∑ r:F, #(onLine S (r,A-r*i))) =
      ∑ l:F, #{r:F | l ∈ onLine S (r,A-r*i)} := by
    simp only [onLine, card_filter,mem_filter,mem_univ,true_and]
    rw [sum_comm]
  rw [D,add_comm p]
  exact E

theorem secondAll (S : F → Finset F) :
    (∑ L ∈ board (univ : Finset F), #(onLine S L)^2) + (∑ i, #(S i)^2) =
      p*size S + (size S)^2 := by
  simp only [sq]
  rw [incidence S univ (fun L=>#(onLine S L)), ← sum_add_distrib,
      mul_comm p, ←mul_add, show size S * (p+size S) = ∑ i, #(S i) * (p+size S) by
        rw [← sum_mul]; rfl]
  apply sum_congr rfl
  intro i _
  have W (u:ℕ) : #(S i)*u = ∑ _ ∈ S i,u := by simp
  rw [W,W, ← sum_add_distrib]
  exact sum_congr rfl fun A Y=>fanCount Y

end

end Torus.Pencil.Arbor.Depth.Falcon
