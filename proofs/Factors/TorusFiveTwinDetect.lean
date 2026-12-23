import TorusFiveTwinProbe
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable (T : Twin q p f)
open Polynomial

theorem Twin.probe {S : Finset (XY q)} (b : XY q) (size : 2*S.card<q-1) :
    ∑ i∈T.S.indices, Strips.probe S b (cell q (f i))=0 := by
  rw [Sheet.indices,sum_image T.S.inj.injOn,sum_product]
  apply sum_eq_zero
  intro r _
  obtain ⟨k,d,e,_,eq⟩ := T.Yquad r
  let G : Q[X] := C k*X^2+C d*X+C e
  have g : G.natDegree≤2 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le).trans (by simp)
    exact (natDegree_mul_le).trans (by simp)
  have w (x:Q) : cell q (f (T.S.key r x))=(eval x X,eval x G) := by
    refine Prod.ext (by simp [cell,T.S.r]) ?_
    change T.Y r x=eval x G
    simp [G,eq]
  simp only [w]
  exact probe_sum b size X G (by simp) g

omit [Fintype I] in
theorem detect {V : Finset I} {g : I→XY q} (b : XY q)
    (missing : b∉V.image g) (total : V.card=q*q)
    (near : V.card ≤ (V.image g).card+7) (large : 43≤q)
    (test : ∀ S : Finset (XY q), 2*S.card<q-1 → ∑ i∈V, probe S b (g i)=0) :
    False := by
  let E := V.image g
  let H := univ \ E
  obtain ⟨R,sub,sz,cover⟩ : ∃ R : Finset I, R ⊆ V ∧ R.card ≤ E.card ∧
      ∀ i∈V, ∃ j∈R, g i=g j := by
    have pre (v : E) : ∃ j∈V, g j=v := mem_image.mp v.property
    choose w h e using pre
    refine ⟨univ.image w,?_,by simpa using card_image_le (s:=univ) (f:=w),?_⟩
    · intro i hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hi
      exact h v
    intro i hi
    let j : E := ⟨_,mem_image_of_mem g hi⟩
    exact ⟨w j,mem_image_of_mem _ (mem_univ _),(e j).symm⟩
  have image : R.image g=E := by
    apply Subset.antisymm (image_mono g sub)
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := cover i hi
    exact mem_image.mpr ⟨j,hj,e.symm⟩
  have card : R.card=E.card := le_antisymm sz (by rw [←image];exact card_image_le)
  have inj := card_image_iff.mp ((congrArg Finset.card image).trans card.symm)
  have holes : H.card+E.card=q*q := by
    rw [show H=univ \ E from rfl,card_sdiff_add_card_eq_card (subset_univ _)]
    simp [XY,ZMod.card]
  let S := (H.erase b) ∪ ((V \ R).image g)
  have small : 2*S.card<q-1 := by
    have le := card_union_le (H.erase b) ((V \ R).image g)
    have er := card_erase_le (s:=H) (a:=b)
    have le' : ((V \ R).image g).card ≤ V.card-R.card :=
      card_image_le.trans (card_sdiff_of_subset sub).le
    change V.card ≤ E.card+7 at near
    unfold S
    omega
  have miss : b∉S := by
    intro e
    rcases mem_union.mp e with v|v
    · exact notMem_erase _ _ v
    exact missing (image_mono g sdiff_subset v)
  have part := test S small
  have zero : ∑ i∈V \ R, probe S b (g i)=0 := sum_eq_zero fun i hi =>
    probe_zero _ (mem_union_right _ (mem_image_of_mem _ hi))
  rw [←sum_sdiff sub,zero,zero_add,←sum_image inj,image] at part
  have all := probe_all b small
  rw [← sum_sdiff (subset_univ E),part,add_zero] at all
  have hb : b∈H := mem_sdiff.mpr ⟨mem_univ _,missing⟩
  have no : ∑ w∈H.erase b, probe S b w=0 :=
    sum_eq_zero fun _ hw => probe_zero _ (mem_union_left _ hw)
  change ∑ w∈H, probe S b w=0 at all
  rw [←sum_erase_add _ _ hb,no,zero_add] at all
  exact probe_ne miss all

#print axioms detect
end Torus.Strips
