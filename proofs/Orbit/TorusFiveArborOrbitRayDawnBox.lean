import TorusFiveArborOrbitRayDawnBound
namespace Torus.Duplex.Ridge.Dawn
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G:Type} [Group G] [Fintype G] {K m n h k d q:ℕ} {S T X Y B:Finset G} {x y z g:G}


def boxes (X:Finset G):Finset ((G×G)×(G×G)):=
  ((X×ˢX)×ˢ(X×ˢX)).filter (fun t=>t.1.1/t.1.2=t.2.1/t.2.2)

omit [Fintype G] in
theorem box {w:G}: ((x,y),(z,w))∈boxes X ↔
    (x∈X ∧ y∈X) ∧ (z∈X ∧ w∈X) ∧ x/y=z/w:=by
  constructor
  · intro H
    obtain ⟨L,R⟩:=mem_filter.mp H
    obtain ⟨A,B⟩:=mem_product.mp L
    exact ⟨mem_product.mp A,mem_product.mp B,R⟩
  rintro ⟨A,B,E⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr A,mem_product.mpr B⟩,E⟩

theorem packed (X:Finset G):energy X=(boxes X).card:=by
  let f:=fun t:(G×G)×(G×G)=>t.1.1/t.1.2
  have E:=sum_card_fiberwise_eq_card_filter (boxes X) univ f
  rw [filter_true_of_mem (fun _ _=>mem_univ _)] at E
  rw [←E]
  apply sum_congr rfl
  intro g _
  rw [sq,count,←card_product]
  apply congrArg card
  ext ⟨⟨x,y⟩,z,w⟩
  rw [mem_product,rep,rep,mem_filter,box]
  change _ ↔ _ ∧ x/y=g
  grind

theorem inverse (X:Finset G):energy X≤energy X⁻¹:=by
  rw [packed,packed]
  let f:=fun t:(G×G)×(G×G)=>((t.1.1⁻¹,t.2.1⁻¹),(t.1.2⁻¹,t.2.2⁻¹))
  apply card_le_card_of_injOn f
  · rintro ⟨⟨x,y⟩,z,w⟩ H
    obtain ⟨⟨L,R⟩,⟨A,B⟩,E⟩:=box.mp H
    apply box.mpr
    refine ⟨⟨by simpa,by simpa⟩,⟨by simpa,by simpa⟩,?_⟩
    have J:x/y*w=z:=by rw [E,div_eq_mul_inv];group
    rw [←J]
    simp only [div_eq_mul_inv]
    group
  intro a _ b _ E
  have C:=congrArg f E
  simpa [f] using C

theorem stock (X:Finset G):X.card^4≤(X/X).card*energy X:=by
  have H:=total X (X/X)
  rw [filter_true_of_mem (fun t I=>mem_div.mpr
    ⟨t.1,(mem_product.mp I).1,t.2,(mem_product.mp I).2,rfl⟩),card_product] at H
  have V:=cauchy (X/X) (count X)
  rw [H] at V
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,sq X.card]
  exact V.trans (Nat.mul_le_mul_left _
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)))

end
end Torus.Duplex.Ridge.Dawn
