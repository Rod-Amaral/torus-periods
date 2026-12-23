import TorusFiveRowTrace
namespace Torus.RowGraph
open Finset Torus.Tree
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y s : ZMod p}

def factors (f : F → F) (x s : F) := ∏ t ∈ absent f x, (s-t)

theorem Trace.key {L : Finset F} (h : Trace f x L) (hy : y∈L) :
    factors f x (slope f x y)*(∏ z ∈ L.erase y, (slope f x y-slope f x z)) = -1 := by
  let T := L.image (slope f x)
  let t := slope f x y
  have tT : t∈T := mem_image_of_mem _ hy
  have eq : absent f x = (univ.erase t) \ (T.erase t) := by
    rw [absent,←h.cover]
    change univ \ T = _
    ext u
    by_cases v : u=t
    · simp [v,tT]
    simp [v]
  have e : (∏ z ∈ L.erase y, (t-slope f x z)) = ∏ a ∈ T.erase t, (t-a) := by
    refine prod_bij (fun z _ => slope f x z) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      obtain ⟨ne,m⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨fun g => ne (h.inj m hy g),mem_image_of_mem _ m⟩
    · intro u hu v hv g
      exact h.inj (mem_erase.mp hu).2 (mem_erase.mp hv).2 g
    intro u hu
    obtain ⟨ne,m⟩ := mem_erase.mp hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp m
    exact ⟨z,mem_erase.mpr ⟨mt (congrArg (slope f x)) ne,hz⟩,rfl⟩
  rw [factors,eq,e,prod_sdiff (erase_subset_erase _ (subset_univ _)),field_product]

theorem Trace.gap {L : Finset F} (h : Trace f x L) :
    (univ.erase x \ L).card = defects f x := by
  rw [card_sdiff_of_subset h.sub,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  have := h.count
  omega

theorem Trace.expand {L : Finset F} (h : Trace f x L) (hy : y∈L) :
    weight f x y = (slope f x y)^(defects f x) *
      ∏ z ∈ L.erase y, (slope f x y-slope f x z) := by
  let U := univ.erase x
  have eq : U.erase y \ L.erase y = U \ L := by
    ext z
    by_cases e : z=y
    · simp [e,hy]
    simp [e]
  have extra : ∏ z ∈ (U \ L), (slope f x y-slope f x z) = (slope f x y)^(defects f x) := by
    have same := prod_congr (rfl : U \ L = U \ L)
      (g:=fun _ => slope f x y) (f:=fun z => slope f x y-slope f x z)
      (fun z hz => by rw [h.allzero _ (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2,sub_zero])
    rw [same,prod_const,h.gap]
  have g := prod_sdiff (erase_subset_erase y h.sub) (f:=fun z => slope f x y-slope f x z)
  rw [eq,extra] at g
  exact g.symm

theorem Oblique.identity (h : Oblique f) (ne : x≠y)
    (ok : defects f x=0 ∨ slope f x y≠0) :
    factors f x (slope f x y)*weight f x y = -((slope f x y)^(defects f x)) := by
  obtain ⟨L,l⟩ := h.trace x
  have hit : y∈L := by
    have e : y∈univ.erase x := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
    by_contra n
    exact ok.elim (fun d => ((card_pos.mpr ⟨y,mem_sdiff.mpr ⟨e,n⟩⟩).ne')
      (l.gap.trans d)) (fun nz => nz (l.allzero y e n))
  rw [l.expand hit,mul_left_comm,l.key hit,mul_neg_one]

#print axioms Oblique.identity
end Torus.RowGraph
