import TorusFiveArborFalconRays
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

open Potential

theorem boardSize (p:ℕ) [Fact p.Prime] :
    (#(board (allR p)):ℚ) = (p:ℚ)*(p-1) := by
  rw [board,card_product,card_univ,ZMod.card,sizeR,mul_comm,Nat.cast_mul,
    Nat.cast_sub (prime p).one_le,Nat.cast_one]

theorem upper (O:7≤p) (K:∀ i, S i ⊆ P) {T:ℚ}
    (H: 2 ≤ T) (J : T ≤ #P) (M:(size S:ℚ)=(p:ℚ)*T) :
    (∑ i, (feeOf S i:ℚ)) ≤ (p:ℚ)*Potential.charge p T #P := by
  let D := board (allR p)
  let f := fun L:F × F => (#(onLine S L):ℚ)
  have E : ∑ L ∈ D, f L = (#D:ℚ)*T := by
    unfold f D
    rw [← Nat.cast_sum, firstMoment, sizeR, Nat.cast_mul, M, boardSize,
      Nat.cast_sub (prime p).one_le, Nat.cast_one]
    ring
  have B : (#(D.filter (fun L=>f L=1)) : ℚ) = ∑ i, (feeOf S i:ℚ) := by
    simp [f,D,privateCount]
  have V := singleVar D f E
  have L : (#(D.filter (fun L=>f L=1)) : ℚ) ≤ (#D:ℚ) := by
    exact_mod_cast card_le_card (filter_subset _ _)
  have C : (#D:ℚ) = (p:ℚ)*(p-1) := boardSize p
  dsimp only at V
  rw [B,C] at V L
  have Y := sqMean (univ : Finset F) (fun i=>(#(S i):ℚ))
  have Z := sqMean P (fun A=>(column S A:ℚ))
  rw [card_univ,ZMod.card,←Nat.cast_sum,show (∑ i, #(S i))=size S by rfl,M] at Y
  rw [←Nat.cast_sum,columnSize K,M] at Z
  apply envelope (by exact_mod_cast O) H J L V _ Y Z
  rw [← M]
  unfold f D
  exact_mod_cast secondMoment K

end

end Torus.Pencil.Arbor.Depth.Falcon
