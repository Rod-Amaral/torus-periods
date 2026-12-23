import TorusFiveArborOrbitRayDawnPaths
namespace Torus.Duplex.Ridge.Dawn
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G:Type} [Group G] [Fintype G] {K m n h k d q:ℕ} {S T X Y B:Finset G} {x y z g:G}


omit [Fintype G] in
theorem discharge (T B:Finset G) (M:0<T.card) (H:16≤K)
    (L:T.card^2≤K^2*(∑g∈B,count T g)) (C:B.card≤K^2*T.card):
    ∃A:Finset G,A⊆T ∧ T.card≤K^4*A.card ∧ (A/A).card≤K^24*T.card:=by
  obtain ⟨y,_,V,W⟩:=neighborhood T B M H L
  let Y:=left T B y
  let A:=core T B K Y
  have P:0<Y.card:=Nat.pos_of_mul_pos_left (lt_of_lt_of_le M V)
  have D:Y⊆T:=filter_subset _ _
  have E:A⊆Y:=filter_subset _ _
  refine ⟨A,E.trans D,V.trans ?_,?_⟩
  · have Z:Y.card≤2*A.card:=enough Y P W
    rw [show K^4=K^3*K by ring,mul_assoc]
    exact Nat.mul_le_mul_left _ (Z.trans (Nat.mul_le_mul_right _ (by omega)))
  let f g:=((records B).filter (fun c=>unpack c=g)).card
  have G:(A/A).card*T.card^3≤K^16*(∑g∈A/A,f g):=by
    apply lower
    intro g J
    obtain ⟨x,I,z,Z,rfl⟩:=mem_div.mp J
    exact (paths_many I Z D V H).trans (Nat.mul_le_mul_left _ (paths_le T B K Y x z))
  have U:∑g∈A/A,f g≤B.card^4:=by
    refine le_trans (le_of_eq (sum_card_fiberwise_eq_card_filter (records B) (A/A) unpack)) ?_
    have R:=card_le_card (show (records B).filter (fun c=>unpack c∈A/A)⊆records B
      from filter_subset _ _)
    refine R.trans (le_of_eq ?_)
    simp only [records,card_product]
    ring
  apply Nat.le_of_mul_le_mul_right _ (pow_pos M 3)
  refine G.trans ((Nat.mul_le_mul_left _ (U.trans (Nat.pow_le_pow_left C 4))).trans ?_)
  exact le_of_eq (by ring)

end
end Torus.Duplex.Ridge.Dawn
