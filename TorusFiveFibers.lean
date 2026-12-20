import TorusFiveNormalize

/-! A five-element row with at most three values and no triple repetition. -/
namespace Torus.Five.Profile
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def fiber (f : K → K) (z : K) := univ.filter fun k => f k = z
def Small (f : K → K) :=
  (univ.image f).card ≤ 3 ∧ ∀ z, (fiber f z).card ≤ 2

def Parts (f : K → K) (c a b : K) :=
  c ≠ a ∧ c ≠ b ∧ a ≠ b ∧
  (fiber f c).card = 1 ∧ (fiber f a).card = 2 ∧ (fiber f b).card = 2 ∧
  ∀ k, f k=c ∨ f k=a ∨ f k=b

theorem partition {f : K → K} (h : Small f) : ∃ c a b, Parts f c a b := by
  let S := univ.image f
  have maps : Set.MapsTo f (univ : Finset K) S := fun i hi => mem_image.mpr ⟨i,hi,rfl⟩
  have eq : 5 = ∑ z ∈ S, (fiber f z).card := by
    have e := card_eq_sum_card_fiberwise maps
    rw [card_univ,ZMod.card] at e
    exact e
  have le := sum_le_card_nsmul S (fun z => (fiber f z).card) 2 (fun z _ => h.2 z)
  rw [← eq,smul_eq_mul] at le
  have count : S.card ≤ 3 := h.1
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp (by omega : S.card=3)
  have opts (k) : f k=a ∨ f k=b ∨ f k=c := by
    have t : f k ∈ S := mem_image.mpr ⟨k,mem_univ _,rfl⟩
    simpa [e] using t
  rw [e,sum_insert (by simp [ab,ac]),sum_insert (by simp [bc]),sum_singleton] at eq
  have x := h.2 a
  have y := h.2 b
  have z := h.2 c
  by_cases u : (fiber f a).card = 1
  · exact ⟨a,b,c,ab,ac,bc,u,by omega,by omega,opts⟩
  by_cases v : (fiber f b).card = 1
  · exact ⟨b,a,c,ab.symm,bc,ac,v,by omega,by omega,fun k => (opts k).elim
      (fun p => Or.inr (Or.inl p)) (Or.imp_right Or.inr)⟩
  exact ⟨c,a,b,ac.symm,bc.symm,ab,by omega,by omega,by omega,fun k => (opts k).elim
    (fun p => Or.inr (Or.inl p)) (fun m => m.elim (fun p => Or.inr (Or.inr p)) Or.inl)⟩

theorem singles {f : K → K} {c : K} (h : (fiber f c).card = 1) :
    ∃ k, f k = c ∧ ∀ j, f j = c → j=k := by
  obtain ⟨k,hk⟩ := card_eq_one.mp h
  have e (i) : f i = c ↔ i=k := by
    have m : i ∈ fiber f c ↔ i=k := by rw [hk,mem_singleton]
    simpa [fiber] using m
  exact ⟨k,(e k).mpr rfl,fun j => (e j).mp⟩

theorem doubles {f : K → K} {a : K} (h : (fiber f a).card = 2) :
    ∃ x y, x ≠ y ∧ f x=a ∧ f y=a ∧ ∀ j, f j=a → j=x ∨ j=y := by
  obtain ⟨x,y,xy,eq⟩ := card_eq_two.mp h
  have e (i) : f i = a ↔ i=x ∨ i=y := by
    have m : i ∈ fiber f a ↔ i=x ∨ i=y := by rw [eq,mem_insert,mem_singleton]
    simpa [fiber] using m
  exact ⟨x,y,xy,(e x).mpr (Or.inl rfl),(e y).mpr (Or.inr rfl),fun j => (e j).mp⟩

#print axioms partition
end Torus.Five.Profile
