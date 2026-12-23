import TorusFiveArborTangentBlocks
namespace Torus.Chain.Canopy.Prism
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.PrimeBudget
open scoped Classical
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Chain.Canopy.Energy
variable {ι κ : Type} {p a d b k j m n h t : ℕ} {u v : ι} {S : Finset ι}
variable {f : ι → Point}
noncomputable section

def twice (S : Finset ι) (D : ι → ι → Prop) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ S, if D x y then 1 else 0

def cluster (g : ι → κ) (x y : ι) := g y = g x

theorem squares [DecidableEq κ] (g : ι → κ) (S : Finset ι) :
    twice S (cluster g) = ∑ i ∈ S.image g, #(S.filter (fun x => g x = i))^2 := by
  rw [twice, ← sum_fiberwise_of_maps_to (t:=S.image g)
    (fun x X => mem_image_of_mem g X)]
  apply sum_congr rfl
  intro i _
  rw [sq]
  have E (u) (U : u ∈ S.filter (fun x => g x = i)) :
      (∑ v ∈ S, if cluster g u v then 1 else 0) = #(S.filter (fun x => g x = i)) := by
    simp [cluster,(mem_filter.mp U).2]
  rw [sum_congr rfl E,sum_const,smul_eq_mul]

theorem split (g : ι → κ) (e : ι → ZMod p) (S : Finset ι) [Fact p.Prime] :
    twice S (cluster g) ≤ p*twice S (fun x y => cluster g x y ∧ e y = e x) := by
  have K (U : Finset ι) : U.card^2 ≤ p * twice U (cluster e) := by
    let B := U.image e
    let q := fun b => #(U.filter (fun x => e x=b))
    have L : B.card ≤ p := by simpa [ZMod.card] using card_le_univ B
    have H : (∑ b ∈ B, q b) = U.card :=
      (card_eq_sum_card_fiberwise (s:=U) (t:=B) (fun x X => mem_image_of_mem e X)).symm
    rw [squares,←H]
    apply le_trans _ (Nat.mul_le_mul_right _ L)
    simpa [B,q] using sum_mul_sq_le_sq_mul_sq B (fun _ => 1) q
  rw [squares,twice,← sum_fiberwise_of_maps_to (t:=S.image g)
    (fun x X => mem_image_of_mem g X),mul_sum]
  apply sum_le_sum
  intro i _
  apply le_trans (K _)
  apply Nat.mul_le_mul_left
  rw [twice]
  apply sum_le_sum
  intro u U
  rw [sum_filter]
  apply sum_le_sum
  intro v _
  by_cases L : g v = i <;> by_cases J : e v = e u <;>
    simp [cluster,(mem_filter.mp U).2,L,J]

end
end Torus.Chain.Canopy.Prism
