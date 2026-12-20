import TorusFiveSubcounts

/-! Recover the row code directly from the three multiplicities. -/
namespace Torus.Five.Profile
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f : K → K} {c a b : K} {r : Row}

def Shows (f : K → K) (r : Row) :=
  Parts f (center r) (center r - radius r) (center r + radius r)

theorem switch (h : Parts f c a b) : Parts f c b a := by
  obtain ⟨ca,cb,ab,x,y,z,all⟩ := h
  exact ⟨cb,ca,ab.symm,x,z,y,fun i => (all i).imp_right Or.symm⟩

theorem encode (h : Small f) (good : Clean f) : ∃ r, Shows f r := by
  obtain ⟨c,a,b,p⟩ := partition h
  obtain ⟨_,_,_,_,e,_,_⟩ := symmetry p good
  have orient : ∀ c a b : K, c ≠ a → b-c = -(a-c) → ∃ r : Row, center r = c ∧
      ((center r-radius r = a ∧ center r+radius r = b) ∨
       (center r-radius r = b ∧ center r+radius r = a)) := by decide +kernel
  obtain ⟨r,er,z⟩ := orient c a b p.1 e
  refine ⟨r,?_⟩
  unfold Shows
  rcases z with ⟨u,v⟩|⟨u,v⟩
  · rw [u,v,er]
    exact p
  rw [u,v,er]
  exact switch p

theorem Shows.count (w : Shows f r) (y : K) :
    (fiber f y).card = weight r y := by
  obtain ⟨ca,cb,ab,x,p,q,all⟩ := w
  unfold weight
  split
  · next e => rw [e,x]
  split
  · rename_i h
    rcases h with e|e
    · rw [e,q]
    rw [e,p]
  next h =>
    rename_i ne
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro k hk
    have e : f k = y := (mem_filter.mp hk).2
    have D := all k
    rw [e] at D
    exact h (D.resolve_left ne).symm

theorem Shows.positions (w : Shows f r) (good : Clean f) :
    ∃ k u : K, u ≠ 0 ∧ ∀ h e : ℤ, tag h → (e=1 ∨ e= -1) →
      f (k+e*arm h*u) = center r + h*radius r := by
  obtain ⟨k,u,nu,fk,_,minus,plus⟩ := symmetry w good
  refine ⟨k,u,nu,?_⟩
  intro h e hh he
  rcases hh with rfl|rfl|rfl
  · simp [arm,fk]
  · rcases he with rfl|rfl
    · simpa [arm,sub_eq_add_neg] using (minus (k+u)).mpr (Or.inl rfl)
    simpa [arm,sub_eq_add_neg] using (minus (k-u)).mpr (Or.inr rfl)
  rcases he with rfl|rfl
  · simpa [arm] using (plus (k+2*u)).mpr (Or.inl rfl)
  simpa [arm,sub_eq_add_neg] using (plus (k-2*u)).mpr (Or.inr rfl)

#print axioms encode
#print axioms Shows.positions
end Torus.Five.Profile
