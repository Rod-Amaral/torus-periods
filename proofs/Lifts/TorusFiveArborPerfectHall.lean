import TorusFiveArborPerfectFlip
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

variable [Fintype κ] [DecidableEq κ] {b:κ×κ→ℕ} {I J:Finset κ}


def row (b:κ×κ→ℕ) (i:κ) := ∑j,b (i,j)
def col (b:κ×κ→ℕ) (j:κ) := ∑i,b (i,j)

omit [DecidableEq κ] in
theorem hallCount (N:0<k) (X:∀i∈I,row b i=k) (Y:∀j,col b j≤k)
    (M:∀i∈I,∀j∉J,b (i,j)=0) : I.card≤J.card := by
  apply Nat.le_of_mul_le_mul_right _ N
  calc
    _=∑i∈I,row b i:=by rw [sum_congr rfl X,sum_const,smul_eq_mul]
    _=∑i∈I,∑j∈J,b (i,j):=by
      apply sum_congr rfl
      intro i L
      exact (sum_subset (subset_univ J) (fun j _ P=>M i L j P)).symm
    _≤∑j∈J,col b j:=by
      rw [sum_comm]
      exact sum_le_sum fun _ _=>sum_le_sum_of_subset (subset_univ _)
    _≤∑_j∈J,k:=sum_le_sum fun _ _=>Y _
    _= _:=by rw [sum_const,smul_eq_mul]

theorem denseMatch (N:0<k) (X:∀i,row b i≤k) (Y:∀j,col b j≤k) :
    ∃σ:κ→κ,Function.Bijective σ ∧
      ∀i,0<b (i,σ i) ∨ (row b i<k ∧ col b (σ i)<k) := by
  let T:=fun i=>univ.filter fun j=>0<b (i,j) ∨ (row b i<k ∧ col b j<k)
  have L (S:Finset κ): S.card≤(S.biUnion T).card:=by
    let V:=S.biUnion T
    have D (i) (I:i∈S) (j) (H:j∉V):
        b (i,j)=0 ∧ (row b i<k → col b j=k):=by
      have W:¬(0<b (i,j) ∨ (row b i<k ∧ col b j<k)):=fun A=>
        H (mem_biUnion.mpr ⟨i,I,mem_filter.mpr ⟨mem_univ _,A⟩⟩)
      have:=Y j
      omega
    by_cases C:∀i∈S,row b i=k
    · exact hallCount (J:=V) N C Y (fun i I j H=>(D i I j H).1)
    push Not at C
    obtain ⟨i,I,A⟩:=C
    have R:row b i<k:=lt_of_le_of_ne (X i) A
    have K:(univ \ V).card≤(univ \ S).card:=by
      apply hallCount (b:=fun z=>b (z.2,z.1)) N _ X
      · intro j U l P
        have L:l∈S:=Classical.byContradiction fun H=>P (mem_sdiff.mpr ⟨mem_univ _,H⟩)
        exact (D _ L _ (mem_sdiff.mp U).2).1
      intro j U
      exact (D _ I _ (mem_sdiff.mp U).2).2 R
    rw [card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _)] at K
    have:=card_le_card (subset_univ S)
    change S.card≤V.card
    omega
  obtain ⟨σ,A,B⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp L
  exact ⟨σ,⟨A,Finite.surjective_of_injective A⟩,fun i=>(mem_filter.mp (B i)).2⟩

end Torus.Decomposition
