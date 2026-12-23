import TorusFivePeakLong
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ} {r i j k l:ZMod p} {c:ℤ}

def CanCut (p a b:ℕ) [Fact p.Prime] (z:ℕ→ℤ) := ∀ t<b, Room p a t z

theorem CanCut.absent (lip:Lip p z) (b:Prefix p (a+1) d z)
    (nr:r≠0) (e:∀ x<p^(a+1),load (a+1) d r z x=0) :
    CanCut p a (d+1) z := by
  induction d generalizing z with
  | zero =>
    intro t ht
    rw [show t=0 by omega]
    exact ⟨r,nr,fun x hx => by rw [e x hx];exact Nat.pow_pos (prime p).pos⟩
  | succ d ih =>
    have q := prefix_quiet lip b e
    have B : Prefix p (a+1) d (Torus.Tree.cut p (a+1) z) := by
      intro x hx y hy
      have g := b x hx y hy
      rw [pow_succ',cut_diff lip q hx hy] at g
      exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp g
    have h := ih (cut_lip lip q) B (fun x hx => by rw [←shift_load lip q d r hx];exact e x hx)
    rintro (_|t) ht
    · exact ⟨r,nr,fun x hx => by rw [q x hx r (mem_units.mpr nr)];exact Nat.pow_pos (prime p).pos⟩
    obtain ⟨u,nu,g⟩ := h t (by omega)
    exact ⟨u,nu,fun x hx => by rw [shift_load lip q t u hx];exact g x hx⟩

theorem Separated.release (s:Separated (a+1) d z i l c)
    (h:Feasible p (a+2) n z) (li:l≠i) (nc:(c:F)≠0) :
    CanCut p a (d+1) (child z i) := by
  obtain ⟨_,u,v⟩ := s.absent_nonzero h li nc
  exact CanCut.absent (Lip.sub h.lip i) (s.initial h.lip) u v

theorem CanCut.next (cut:CanCut p a d z) (deny:¬CanCut p a (d+1) z)
    (h:Feasible p (a+1) n z) (nr:r≠0) :
    ∃ x<p^(a+1), load (a+1) d r z x=p^a := by
  by_contra! no
  apply deny
  intro t ht
  by_cases lt:t<d
  · exact cut _ lt
  rw [show t=d by omega]
  exact ⟨r,nr,fun x hx => lt_of_le_of_ne (load_any h.free hx nr) (no _ hx)⟩

#print axioms Separated.release
end Torus.Pencil
