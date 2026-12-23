import TorusFivePairedBeam

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u : ℤ} {D : Point} {t : ZMod p}

def Represents (a k : ℕ) (u : ℤ) (D : Point) :=
  ∀ P Q, OnRay (W a) (H a) P Q D ↔ Agree (a+1+k) (stripe k u P) (stripe k u Q)

theorem Beam.exists (h : Beam a k u) : ∃ D, short a D ∧ Represents a k u D := by
  obtain ⟨pos,hi,hu⟩ := h
  by_cases unit : ¬2∣u
  · obtain ⟨t,nt,inv⟩ := inv_odd unit a
    refine ⟨(t.val,2^k), Or.inl ⟨k-1,mem_range.mpr (by omega),t,
      mem_filter.mpr ⟨mem_univ _,nt⟩,by rw [Nat.sub_add_cancel pos]⟩,ray_odd hi inv⟩
  have div := not_not.mp unit
  have e := hu.resolve_left unit
  subst k
  let t := Relations.red (show 0<W a by unfold W;positivity) u
  have tu : Agree (a+1) (t.val:ℤ) u := by
    simpa only [Agree,W,Nat.cast_pow,Nat.cast_ofNat] using Relations.red_eq
      (show 0<W a by unfold W;positivity) u
  have even := (down tu (show 1≤a+1 by omega)).dvd_iff.mpr (by simpa using div)
  refine ⟨(1,2^a*t.val),Or.inr ⟨t,mem_filter.mpr ⟨mem_univ _,by simpa using even⟩,rfl⟩,?_⟩
  intro P Q
  rw [stripe_iff]
  simp only [OnRay,H,W,Nat.cast_pow,Nat.cast_ofNat,mul_one]
  constructor
  · rintro ⟨m,x,y⟩
    rw [mul_left_comm m] at y
    rw [mul_assoc ((2:ℤ)^a)]
    exact y.trans (scale a (by
      rw [mul_comm m]
      exact tu.mul x.symm))
  intro h
  refine ⟨Q.1-P.1,by rfl,?_⟩
  rw [mul_left_comm (Q.1-P.1)]
  rw [mul_assoc ((2:ℤ)^a)] at h
  refine h.trans (scale a ?_)
  rw [mul_comm (Q.1-P.1)]
  exact tu.symm.mul_right _

omit [Fact p.Prime] in
theorem Represents.on (e : Represents a k u D) (B : Board a p) (P : Point) (i : Idx a p) :
    i∈B.on P D ↔ Agree (a+1+k) (stripe k u P) (stripe k u (B.f i)) := by
  rw [Board.on,mem_filter,e]
  exact and_iff_right (mem_univ _)

theorem Flat.stripe_eq (base : Flat B z t (a+k)) (f : Column B z b F)
    (u : ℤ) (r) (g : r∉B.bad z b) :
    Agree (a+k) (stripe k u (B.f (F t))) (stripe k u (B.f (F r))) := by
  have x := (f.loc t).trans (f.loc r).symm
  have q := scale k (x.mul_left u)
  unfold stripe
  rw [mul_assoc,mul_assoc]
  exact (base f r g).sub (down q (by omega))

#print axioms Beam.exists
end Torus.Paired
