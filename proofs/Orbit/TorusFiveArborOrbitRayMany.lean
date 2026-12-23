import TorusFiveArborOrbitRayAcross

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {m n r s:ℕ} {I:Type} [Fintype I]  {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {V:Finset I}

local notation "M" => ZMod m

omit [Fact p.Prime] in
theorem share_many [NeZero m] (R:2≤m) (W:M→Finset (XY p)) (c:ℕ)
    (hu:∀x,(W x).card≤p+1) (hl:m*(p+1)≤(∑x,(W x).card)+d)
    (hs:∀x,0≠x→(W 0\W x).card+(W x\W 0).card≤2*c):
    ∃T:Finset (XY p),p+1≤T.card+(d/2+(m-1)*c) ∧ ∀x,T⊆W x:=by
  let V:Finset M:=univ.erase 0
  let G (x:M):=W 0\W x
  let U:=V.biUnion G
  have B (x) (hx:x∈V): 2*(G x).card+(W x).card≤2*c+(W 0).card:=by
    have X:=hs x (mem_erase.mp hx).1.symm
    have A:=card_sdiff_add_card_inter (W 0) (W x)
    have A':=card_sdiff_add_card_inter (W x) (W 0)
    rw [inter_comm (W x)] at A'
    unfold G
    omega
  have X:=sum_le_sum B
  have v:V.card=m-1:=by rw [show V=univ.erase 0 from rfl,card_erase_of_mem (mem_univ _),
    card_univ,ZMod.card]
  rw [sum_add_distrib,←mul_sum,sum_const,v,smul_eq_mul,mul_add,mul_left_comm _ 2] at X
  have D:U.card≤∑x∈V,(G x).card:=card_biUnion_le
  have Y:=(card_sdiff_add_card_inter (W 0) U)
  have Z:=(card_le_card (inter_subset_right (s₁:=W 0) (s₂:=U)))
  rw [←add_sum_erase _ (fun x=>(W x).card) (mem_univ 0)] at hl
  change _≤(W 0).card+(∑x∈V,(W x).card)+d at hl
  have E:(m-1)*(W 0).card=(m-2)*(W 0).card+(W 0).card:=by
    rw [show m-1=m-2+1 by omega,add_mul,one_mul]
  have C:(m-2)*(p+1)+2*(p+1)=m*(p+1):=by rw [←add_mul,Nat.sub_add_cancel R]
  have a:=Nat.mul_le_mul_left (m-2) (hu 0)
  refine ⟨W 0\U,by omega,?_⟩
  intro x z hz
  obtain ⟨u,n⟩:=mem_sdiff.mp hz
  by_cases e:x=0
  · exact e.symm ▸ u
  exact by_contra fun t=>n (mem_biUnion.mpr
    ⟨x,mem_erase.mpr ⟨e,mem_univ _⟩,mem_sdiff.mpr ⟨u,t⟩⟩)

open Ovals
variable [NeZero m] (H:Multi m n p d f) (G:distributed m p d f)
include H G

theorem many_common (hm:2≤m):
    ∃T:Finset (XY p),p+1≤T.card+lossAcross m d ∧ ∀x:M,T⊆scene p f x:=by
  apply share_many hm _ (horizon m d)
  · intro x
    rw [(H.rows _).2.1]
    exact (H.column x).1
  · have E (x:M):(scene p f x).card=(part univ (base m f) x).card:=(H.rows x).2.1
    simp_rw [E,total,card_univ]
    exact H.size
  exact fun x _=>across H G 0 x

theorem many_labels (hm:2≤m):Labels m n (p+1-lossAcross m d):=by
  obtain ⟨T,large,hs⟩:=many_common H G hm
  apply Labels.mono (t:=T.card) _ (by omega)
  apply all_common (Tree.prime p) H.co f H.cap T rfl
  intro z hz i
  obtain ⟨l,hl,e⟩:=mem_image.mp (hs (i.val:ZMod m) hz)
  refine ⟨l,?_,e⟩
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
  exact (mem_part.mp hl).2

end
end Torus.OrbitRay
