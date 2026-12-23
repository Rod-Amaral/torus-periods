import TorusFiveArborOrbitRayDawnBox
namespace Torus.Duplex.Ridge.Dawn
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G:Type} [Group G] [Fintype G] {K m n h k d q:ℕ} {S T X Y B:Finset G} {x y z g:G}


theorem scale (T X A:Finset G) (K:ℕ) (M:0<T.card)
    (R:(X⁻¹*X).card≤K^24*T.card):
    (A*popular X (K^41) T.card*X).card≤K^65*(A*X).card:=by
  let W:=(A*X)×ˢ(X⁻¹*X)
  let f:=fun t:G×G=>t.1*t.2
  let E:=A*popular X (K^41) T.card*X
  have P (g) (I:g∈E):T.card≤K^41*(W.filter (fun t=>f t=g)).card:=by
    obtain ⟨z,Z,x,U,rfl⟩:=mem_mul.mp I
    obtain ⟨a,L,b,B,rfl⟩:=mem_mul.mp Z
    refine le_trans (pop.mp B) (Nat.mul_le_mul_left _ ?_)
    apply card_le_card_of_injOn (fun t:G×G=>(a*t.1,t.2⁻¹*x))
    · rintro ⟨u,v⟩ V
      obtain ⟨C,D,rfl⟩:=rep.mp V
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_mul.mpr ⟨a,L,u,C,rfl⟩,
        mem_mul.mpr ⟨v⁻¹,by simpa,x,U,rfl⟩⟩,?_⟩
      simp only [f]
      simp only [div_eq_mul_inv]
      group
    rintro ⟨u,v⟩ _ ⟨u',v'⟩ _ H
    simpa using H
  have H:=lower E (fun g=>(W.filter (fun t=>f t=g)).card) P
  rw [sum_card_fiberwise_eq_card_filter W E f] at H
  apply Nat.le_of_mul_le_mul_right _ M
  refine H.trans ((Nat.mul_le_mul_left _ (card_filter_le _ _)).trans ?_)
  rw [show W=(A*X)×ˢ(X⁻¹*X) by rfl,card_product]
  calc
    _≤K^41*((A*X).card*(K^24*T.card)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ R)
    _=_:=by ring

theorem powers (T X:Finset G) (K:ℕ) (M:0<T.card) (V:0<X.card)
    (C:X.card≤T.card) (R:(X⁻¹*X).card≤K^24*T.card) (k:ℕ):
    ((popular X (K^41) T.card)^k).card≤K^(65*k)*T.card:=by
  let B:=popular X (K^41) T.card
  have H:(B^k*X).card≤K^(65*k)*T.card:=by
    induction k with
    | zero=>simpa using C
    | succ k ih=>
      rw [pow_succ]
      refine (scale T X (B^k) K M R).trans ((Nat.mul_le_mul_left (K^65) ih).trans ?_)
      exact le_of_eq (by rw [Nat.mul_succ,add_comm,pow_add,mul_assoc])
  obtain ⟨x,I⟩:=card_pos.mp V
  exact (card_le_card_of_injOn (· * x) (t:=B^k*X)
    (fun z Z=>mem_mul.mpr ⟨z,Z,x,I,rfl⟩) (fun _ _ _ _ E=>mul_right_cancel E)).trans H

end
end Torus.Duplex.Ridge.Dawn
