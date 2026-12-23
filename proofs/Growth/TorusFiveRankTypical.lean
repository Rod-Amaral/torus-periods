import TorusFiveRankForecast
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

noncomputable def exceptional (k d N:ℕ) := (layer k N).filter (fun m=>¬ prediction k d m)

theorem quantitative (hk:2≤k) (hd:0<d) :
    ∃C:ℕ,∃N₀:ℕ,∀N≥N₀,
      heightIndex N*(exceptional k d N).card ≤ C*(layer k N).card ∧ 0<(layer k N).card:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hk
  rw [add_comm 2 j]
  let s:=2*(j+2)+2*d+(j+1)*((j+2)*d+2)
  obtain ⟨C,N₀,h⟩:=sparse (by unfold s;omega:0<s) j
  refine ⟨C,N₀,?_⟩
  intro N hn
  obtain ⟨v,z⟩:=h N hn
  refine ⟨le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) v,z⟩
  intro m hm
  obtain ⟨inc,ban⟩:=mem_filter.mp hm
  exact mem_filter.mpr ⟨inc,fun g=>ban (clear.predict g hd
    (by unfold s;omega) (by unfold s;omega) (by unfold s;omega))⟩

theorem typical (hk:2≤k) (hd:0<d) (D:ℕ) :
    ∃N₀:ℕ,∀N≥N₀, D*(exceptional k d N).card < (layer k N).card:=by
  obtain ⟨C,N₀,h⟩:=quantitative hk hd
  refine ⟨max N₀ (scaleTop ((C+1)*D)),?_⟩
  intro N hn
  obtain ⟨a,b⟩:=max_le_iff.mp hn
  obtain ⟨e,p⟩:=h N a
  apply Nat.lt_of_mul_lt_mul_left (a:=C+1)
  rw [←mul_assoc]
  exact ((Nat.mul_le_mul_right _ (index_le b)).trans e).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self C) p)

theorem prediction.verified (h:prediction k d m) :
    (∀n:ℕ,0<n → (HasSet m n (2*m) ↔ m^2∣n)) ∧
    (∃P, SetPeriod m P ∧ d*P<m^(k+1)) ∧
    ∀P, SetPeriod m P → m^((k+1)*d)<m*P^d:=by
  obtain ⟨pm,_,test,_,u,l⟩:=h
  exact ⟨test,⟨_,(all_widths _ pm).1.1,u⟩,fun _ hp=>l.trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((all_widths _ pm).1.2 hp) _))⟩

#print axioms quantitative
#print axioms typical
#print axioms prediction.verified

end Torus.Distribution.Rank
