import TorusFiveDuoTie
namespace Torus.Mirror.Spin.Duo
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Torus.Chord Polynomial
variable {D:Curve p}
local notation "P" => Polynomial (ZMod p)

theorem mass (g:Closed D S T) (r:Closed D V W) (dis:Disjoint S V) (out:Disjoint T W) :
    (∑t∈S,∑x∈S,(secants D T t x).card)≤T.card*(p+3-2*V.card) := by
  have b (z:F) (hz:z∈T) : S.card ≤ loss S (flip D z)+(p+3-2*V.card) := by
    have ne:=g.right z hz
    have c:=limit r dis ne (disjoint_left.mp out hz)
    have sub:S.image (flip D z) ⊆ ((miss S (flip D z)).image (flip D z)) ∪
        (S.image (flip D z) ∩ S):=by
      intro x hx
      by_cases w:x∈S
      · exact mem_union_right _ (mem_inter.mpr ⟨hx,w⟩)
      obtain ⟨t,ht,rfl⟩:=mem_image.mp hx
      exact mem_union_left _ (mem_image.mpr ⟨t,mem_miss.mpr ⟨ht,w⟩,rfl⟩)
    have u:=(card_le_card sub).trans (card_union_le _ _)
    rw [card_image_of_injective _ (flip_inj ne),card_image_of_injective _ (flip_inj ne)] at u
    unfold loss
    omega
  have w:=sum_le_sum b
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at w
  rw [sum_comm]
  have :=g.upper
  omega

omit [Fact p.Prime] in
theorem room (hp:69≤p) (s:p≤2*n+7) (t:2*k≤p+3) (q:u≤4) :
    k*u<(n-2)*(u+1):=by
  have w:k≤n-2+7:=by omega
  nlinarith only [Nat.mul_le_mul_right u w,q,show 28<n-2 by omega]

theorem rows (g:Closed D S T) (r:Closed D V W) (dis:Disjoint S V) (out:Disjoint T W)
    (hp:69≤p) (s:p≤2*S.card+7) (t:2*T.card≤p+3) (q:p≤2*V.card+1) :
    2<(S.filter (fun t=> (∑x∈S,(secants D T t x).card)≤p+3-2*V.card)).card := by
  let h:=p+3-2*V.card
  let M (t:F):= ∑x∈S,(secants D T t x).card
  let U:=S.filter (fun t=>M t≤h)
  change 2<U.card
  have y:=mass g r dis out
  have w:=room hp s t (by unfold h;omega:h≤4)
  have f:=sum_le_sum (s:=S \ U) (fun x hx=>(show h+1≤M x from Nat.lt_of_not_ge
    (fun e=>(mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,e⟩))))
  have c:=f.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _=>Nat.zero_le _))
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (show U⊆S from filter_subset _ _)] at c
  by_contra! no
  exact w.not_ge ((Nat.mul_le_mul_right (h+1) (Nat.sub_le_sub_left no _)).trans (c.trans y))

#print axioms rows

end
end Torus.Mirror.Spin.Duo
