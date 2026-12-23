import TorusFiveArborOrbitRayScan

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S A B:Finset (XY p)} {x y:XY p} {s:Option (ZMod p)}

theorem singles_card (S:Finset (XY p)):
    (singles S).card=∑x∈S,(free_rays x S).card:=by
  let G (x:XY p):=(free_rays x S).image (beam x)
  have e (x) (hx:x∈S) (L:Focal p): L∈G x ↔ scan S L={x}:=by
    constructor
    · intro h
      obtain ⟨s,hs,rfl⟩:=mem_image.mp h
      exact (scan_single hx).mpr hs
    intro h
    have H:x∈scan S L:=h.symm ▸ mem_singleton_self x
    have a:beam x L.1=L:=Prod.ext rfl (mem_scan.mp H).2
    exact mem_image.mpr ⟨L.1,(scan_single hx).mp (a.symm ▸ h),a⟩
  have B:singles S=S.biUnion G:=by
    ext L
    simp only [singles,mem_filter,mem_univ,true_and,card_eq_one,mem_biUnion]
    exact ⟨fun ⟨x,h⟩=>by
      have hx: x∈S := (mem_scan.mp (show x∈scan S L by rw [h];simp)).1
      exact ⟨x,hx,(e x hx L).mpr h⟩,fun ⟨x,hx,h⟩=>⟨x,(e x hx L).mp h⟩⟩
  have ds:Set.PairwiseDisjoint S G:=by
    intro x hx y hy ne
    apply disjoint_left.mpr
    exact fun L A B=>ne (singleton_inj.mp (((e x hx L).mp A).symm.trans ((e y hy L).mp B)))
  rw [B,card_biUnion ds]
  exact sum_congr rfl fun _ _=>card_image_of_injective _ fun _ _ h=>congrArg Prod.fst h

theorem singles_lower (S:Finset (XY p)):
    S.card*(p+2-S.card)≤(singles S).card:=by
  rw [singles_card]
  apply le_trans (le_of_eq (show S.card*(p+2-S.card)=∑_∈S,(p+2-S.card) by simp))
  apply sum_le_sum
  intro x hx
  have E:=card_sdiff_add_card_eq_card (subset_univ ((S.erase x).image (dir x)))
  rw [card_univ,Fintype.card_option,ZMod.card] at E
  have F:=card_image_le (f:=dir x) (s:=S.erase x)
  rw [card_erase_of_mem hx] at F
  have P₁:=card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  unfold free_rays
  omega

theorem singles_arc (h:Arc S):
    (singles S).card=S.card*(p+2-S.card):=by
  rw [singles_card]
  have E (x) (hx:x∈S):(free_rays x S).card=p+2-S.card:=by
    have :=rays_card h hx
    omega
  rw [sum_congr rfl E,sum_const,smul_eq_mul]

theorem scan_le_two (h:Arc S) (L:Focal p):(scan S L).card≤2:=by
  by_contra! e
  obtain ⟨x,hx,y,hy,ne⟩:=one_lt_card.mp (show 1<(scan S L).card by omega)
  obtain ⟨z,hz,o⟩:=exists_mem_notMem_of_card_lt_card
    (show ({x,y}:Finset (XY p)).card<(scan S L).card by simp [ne];omega)
  simp only [mem_insert,mem_singleton,not_or] at o
  have E (a:XY p) (ha:a∈scan S L):ev x L.1 a=0:=
    offset_eq.mp ((mem_scan.mp hx).2.trans (mem_scan.mp ha).2.symm)
  exact h _ (mem_scan.mp hx).1 _ (mem_scan.mp hy).1 _ (mem_scan.mp hz).1 ne
    (Ne.symm o.1) (Ne.symm o.2) (three_ev L.1 x y z (E x hx) (E y hy) (E z hz))

end
end Torus.OrbitRay
