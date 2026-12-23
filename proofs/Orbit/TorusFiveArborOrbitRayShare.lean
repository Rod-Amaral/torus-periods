import TorusFiveArborOrbitRayStrip

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S A B:Finset (XY p)} {x y:XY p} {s:Option (ZMod p)}

variable {m:ℤ} {V:Finset I}

omit [Fact p.Prime] in
theorem share (W:Q→Finset (XY p)) (c:ℕ)
    (hu:∀x,(W x).card≤p+1) (hl:q*(p+1)≤(∑x,(W x).card)+d)
    (hs:∀x,0≠x→(W 0\W x).card+(W x\W 0).card≤2*c):
    ∃T:Finset (XY p),p+1≤T.card+(d/2+(q-1)*c) ∧ ∀x,T⊆W x:=by
  let V:Finset Q:=univ.erase 0
  let G (x:Q):=W 0\W x
  let U:=V.biUnion G
  have B (x) (hx:x∈V): 2*(G x).card+(W x).card≤2*c+(W 0).card:=by
    have X:=hs x (mem_erase.mp hx).1.symm
    have A:=card_sdiff_add_card_inter (W 0) (W x)
    have A':=card_sdiff_add_card_inter (W x) (W 0)
    rw [inter_comm (W x)] at A'
    unfold G
    omega
  have X:=sum_le_sum B
  have v:V.card=q-1:=by rw [show V=univ.erase 0 from rfl,card_erase_of_mem (mem_univ _),
    card_univ,ZMod.card]
  rw [sum_add_distrib,←mul_sum,sum_const,v,smul_eq_mul,mul_add,mul_left_comm _ 2] at X
  have D:U.card≤∑x∈V,(G x).card:=card_biUnion_le
  have Y:=(card_sdiff_add_card_inter (W 0) U)
  have Z:=(card_le_card (inter_subset_right (s₁:=W 0) (s₂:=U)))
  rw [←add_sum_erase _ (fun x=>(W x).card) (mem_univ 0)] at hl
  change _≤(W 0).card+(∑x∈V,(W x).card)+d at hl
  have R:=(Tree.prime q).two_le
  have E:(q-1)*(W 0).card=(q-2)*(W 0).card+(W 0).card:=by
    rw [show q-1=q-2+1 by omega,add_mul,one_mul]
  have C:(q-2)*(p+1)+2*(p+1)=q*(p+1):=by rw [←add_mul,Nat.sub_add_cancel R]
  have a:=Nat.mul_le_mul_left (q-2) (hu 0)
  refine ⟨W 0\U,by omega,?_⟩
  intro x z hz
  obtain ⟨u,n⟩:=mem_sdiff.mp hz
  by_cases e:x=0
  · exact e.symm ▸ u
  exact by_contra fun t=>n (mem_biUnion.mpr
    ⟨x,mem_erase.mpr ⟨e,mem_univ _⟩,mem_sdiff.mpr ⟨u,t⟩⟩)

def shade (q d:ℕ):=d/2+(q-1)*(q*q*(d+2))

variable (H:Panel q p d V f m)
include H

theorem Panel.shared (ho:2<q) (lt:∀r,¬heavy q p d V f m r):
    ∃T:Finset (XY p),p+1≤T.card+shade q d ∧ ∀x:Q,T⊆strip p V f x:=by
  have E (x:Q):strip p V f x=track p V f m x 0 0:=by
    simp [strip,track,lane,slab]
  have C (x:Q):(strip p V f x).card=(part V (base q f) x).card:=by
    rw [E,(H.close x 0 0).2.2.1]
    simp [lane,slab]
  apply share _ (q*q*(d+2))
  · intro x
    rw [E,(H.close x 0 0).2.2.1]
    exact (H.close x 0 0).1
  · simp_rw [C,total]
    exact H.size
  intro x ne
  exact (H.strip_loss ho 0 x ne lt).trans (le_of_eq (by ring))

end
end Torus.OrbitRay
