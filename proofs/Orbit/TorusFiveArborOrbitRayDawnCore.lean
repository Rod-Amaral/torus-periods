import TorusFiveArborOrbitRayDawnNeighborhood
namespace Torus.Duplex.Ridge.Dawn
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G:Type} [Group G] [Fintype G] {K m n h k d q:ℕ} {S T X Y B:Finset G} {x y z g:G}


def bad_row (T B:Finset G) (K:ℕ) (Y:Finset G) (x:G):Finset G:=
  Y.filter (fun z=>(x,z)∈bad T B K)
def core (T B:Finset G) (K:ℕ) (Y:Finset G):Finset G:=
  Y.filter (fun x=>4*(bad_row T B K Y x).card≤Y.card)

omit [Fintype G] in
theorem enough (Y:Finset G) (M:0<Y.card)
    (J:16*(faults T B K Y).card≤Y.card^2):
    Y.card≤2*(core T B K Y).card:=by
  let D:=Y\core T B K Y
  let f:=fun x=> (bad_row T B K Y x).card
  have E:∑x∈Y,f x=(faults T B K Y).card:=by
    simp only [f,bad_row,faults,card_filter,sum_product]
  have C:D.card*Y.card≤4*(∑x∈D,f x):=by
    apply lower
    intro x I
    obtain ⟨A,G⟩:=mem_sdiff.mp I
    exact (lt_of_not_ge (fun e=>G (mem_filter.mpr ⟨A,e⟩))).le
  have H:∑x∈D,f x≤(faults T B K Y).card:=by
    rw [←E]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _=>Nat.zero_le _)
  have L:2*D.card≤Y.card:=by
    apply Nat.le_of_mul_le_mul_right _ M
    nlinarith only [H,C,J,Nat.zero_le (faults T B K Y).card]
  have A:Y.card≤D.card+(core T B K Y).card:=card_le_card_sdiff_add_card
  omega

def middle (T B:Finset G) (K:ℕ) (Y:Finset G) (x z:G):Finset G:=
  Y\(bad_row T B K Y x ∪ bad_row T B K Y z)

omit [Fintype G] in
theorem enough_middle (I:x∈core T B K Y) (J:z∈core T B K Y):
    Y.card≤2*(middle T B K Y x z).card:=by
  have L:=card_union_le (bad_row T B K Y x) (bad_row T B K Y z)
  have V:=card_le_card_sdiff_add_card (s:=Y)
    (t:=bad_row T B K Y x ∪ bad_row T B K Y z)
  have :=(mem_filter.mp I).2
  have :=(mem_filter.mp J).2
  unfold middle
  omega

omit [Fintype G] in
theorem enough_path (I:x∈core T B K Y) (J:z∈core T B K Y)
    (L:Y⊆T) (R:y∈middle T B K Y x z):
    T.card^2≤K^12*((right T B x ∩ right T B y).card*(right T B z ∩ right T B y).card):=by
  obtain ⟨V,N⟩:=mem_sdiff.mp R
  have C:T.card≤K^6*(right T B x ∩ right T B y).card:=by
    by_contra! h
    exact N (mem_union_left _ (mem_filter.mpr ⟨V,mem_filter.mpr
      ⟨mem_product.mpr ⟨L (mem_filter.mp I).1,L V⟩,h⟩⟩))
  have D:T.card≤K^6*(right T B z ∩ right T B y).card:=by
    by_contra! h
    exact N (mem_union_right _ (mem_filter.mpr ⟨V,mem_filter.mpr
      ⟨mem_product.mpr ⟨L (mem_filter.mp J).1,L V⟩,h⟩⟩))
  nlinarith only [Nat.mul_le_mul C D]

end
end Torus.Duplex.Ridge.Dawn
