import TorusFiveArborFlowReview
import Mathlib.Combinatorics.Additive.CauchyDavenport
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b k t u v w q h r m n D:ℕ} [Fact p.Prime]
variable {X Y Z:Finset (ZMod p)} {f g l:ZMod p→ℕ}

theorem sparse (A:X.Nonempty) (B:Y.Nonempty) (C:Z.Nonempty)
    (J:∀x∈X,∀y∈Y,∀z∈Z,x+y+z≠0):X.card+Y.card+Z.card≤p+1:=by
  have K:=ZMod.cauchy_davenport (Fact.out:p.Prime) A B
  have U:Disjoint (X+Y) (Z.image Neg.neg):=by
    rw [disjoint_left]
    intro x P Q
    obtain ⟨i,I,j,H,rfl⟩:=mem_add.mp P
    obtain ⟨z,V,E⟩:=mem_image.mp Q
    exact J i I j H z V (by rw [←E,neg_add_cancel])
  have W:=card_le_univ ((X+Y)∪(Z.image Neg.neg))
  rw [card_union_of_disjoint U,card_image_of_injective _ neg_injective,ZMod.card] at W
  have:=card_pos.mpr C
  omega

omit [Fact p.Prime] in
theorem layers (X:Finset (ZMod p)) (f:ZMod p→ℕ) (u:ℕ):
    ∑i∈range u,(X.filter fun x=>i<f x).card≤∑x∈X,f x:=by
  have E (i:ℕ):(X.filter fun x=>i<f x).card=∑x∈X,if i<f x then 1 else 0:=by
    simp
  simp only [E]
  rw [sum_comm]
  refine sum_le_sum fun x _=>?_
  simp only [sum_boole,Nat.cast_id]
  exact (card_le_card (show (range u).filter (fun i=>i<f x)⊆range (f x)
    from fun _ H=>mem_range.mpr (mem_filter.mp H).2)).trans (card_range _).le

#print axioms sparse

end Torus.Compression.Sums
