import TorusFiveArborOrbitRayDawnPowers
namespace Torus.Duplex.Ridge.Dawn
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G:Type} [Group G] [Fintype G] {K m n h k d q:ℕ} {S T X Y B:Finset G} {x y z g:G}


omit [Fintype G] in
theorem rev_count (X:Finset G) (g:G):count X g≤count X g⁻¹:=by
  apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
  rintro ⟨x,y⟩ I
  obtain ⟨L,R,rfl⟩:=rep.mp I
  exact rep.mpr ⟨R,L,by simp⟩

omit [Fintype G] in
theorem one_count (X:Finset G):count X 1=X.card:=by
  refine le_antisymm (count_le X 1) ?_
  apply card_le_card_of_injOn (fun x=>(x,x))
  · exact fun _ I=>rep.mpr ⟨I,I,by simp⟩
  exact fun _ _ _ _ E=>(Prod.mk.inj E).1

structure Large (T B:Finset G) (K:ℕ):Prop where
  one:(1:G)∈B
  inv:∀g∈B,g⁻¹∈B
  size:T.card≤K^41*B.card
  many:T.card^2≤K^41*(∑g∈B,count T g)
  bound:∀k:ℕ,(B^k).card≤K^(65*k)*T.card

theorem extract (T:Finset G) (M:0<T.card) (H:16≤K)
    (I:∀g∈T,g⁻¹∈T) (E:T.card^3≤K*energy T):
    ∃B:Finset G,Large T B K:=by
  have P:2*K≤K^2:=by nlinarith
  obtain ⟨Y,V,N,C⟩:=discharge T (popular T (K^2) T.card) M H
    (picked T le_rfl M E P) (pop_bound T M _)
  let X:=Y⁻¹
  have D:X⊆T:=by
    intro x L
    simpa using I _ (V (show x⁻¹∈Y by simpa [X] using L))
  have A:X.card≤T.card:=card_le_card D
  have L:T.card≤K^4*X.card:=by rwa [show X=Y⁻¹ from rfl,card_inv]
  have F:T.card^3≤K^40*energy X:=by
    have H₁:=(Nat.pow_le_pow_left N 4).trans (le_of_eq (Nat.mul_pow _ _ 4))
    have U:=(stock Y).trans (Nat.mul_le_mul C (inverse Y))
    apply Nat.le_of_mul_le_mul_left _ M
    calc
      _=T.card^4:=by ring
      _≤_:=H₁
      _≤_:=Nat.mul_le_mul_left _ U
      _=T.card*(K^40*energy X):=by unfold X;ring
  have Q:2*K^40≤K^41:=by
    rw [show K^41=K*K^40 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  let B:=popular X (K^41) T.card
  refine ⟨B,?_,?_,picked_size X A M F Q,?_,?_⟩
  · rw [show B=popular X (K^41) T.card by rfl,pop,one_count]
    exact L.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  · intro g J
    exact pop.mpr ((pop.mp J).trans (Nat.mul_le_mul_left _ (rev_count X g)))
  · refine (picked X A M F Q).trans (Nat.mul_le_mul_left _ (sum_le_sum ?_))
    intro g _
    apply card_le_card
    intro p Z
    obtain ⟨L,J⟩:=mem_filter.mp Z
    exact mem_filter.mpr ⟨mem_product.mpr ⟨D (mem_product.mp L).1,D (mem_product.mp L).2⟩,J⟩
  have R:(X⁻¹*X).card≤K^24*T.card:=by
    unfold X
    rw [inv_inv]
    have W:Y*Y⁻¹⊆Y/Y:=by
      intro g G
      obtain ⟨x,A,y,J,rfl⟩:=mem_mul.mp G
      exact mem_div.mpr ⟨x,A,y⁻¹,by simpa using J,by simp [div_eq_mul_inv]⟩
    exact (card_le_card W).trans C
  exact powers T X K M (Nat.pos_of_mul_pos_left (lt_of_lt_of_le M L)) A R

end
end Torus.Duplex.Ridge.Dawn
