import TorusFivePeakMajority
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d k:ℕ} {i l:ZMod p} {c:ℤ}

def Room (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) :=
  ∃ r:ZMod p, r≠0 ∧ ∀ x<p^(a+1), load (a+1) d r z x<p^a

theorem Room.price (ha:0<a) (h:Feasible p (a+1) n z)
    (chain:∀ t<k, Room p a t z) : heightIndex p (a+1)+k≤n := by
  induction k generalizing n z with
  | zero =>
    by_contra! e
    have high := index_high p (show 1<a+1 by omega)
    have g := h.raise_height (b:=heightIndex p (a+1)-1) (by omega)
    have := (feasible_iff (by omega : 0<a+1)
      (by omega : a+1≤heightIndex p (a+1)-1)).mp ⟨_,g⟩
    omega
  | succ k ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 from by
      intro e
      have high := index_high p (show 1<a+1 by omega)
      have g := h.raise_height (b:=heightIndex p (a+1)-1) (by omega)
      have := (feasible_iff (by omega : 0<a+1)
        (by omega : a+1≤heightIndex p (a+1)-1)).mp ⟨_,g⟩
      omega)
    obtain ⟨r,nr,small⟩ := chain 0 (Nat.succ_pos k)
    have q := spare h.lip (limited h.free) nr small
    have more : ∀ t<k, Room p a t (Torus.Tree.cut p (a+1) z) := by
      intro t ht
      obtain ⟨s,ns,thin⟩ := chain (t+1) (by omega)
      exact ⟨s,ns,fun x hx => by rw [←shift_load h.lip q _ _ hx];exact thin x hx⟩
    have := ih (h.cut q) more
    omega

theorem Room.remove (h:Feasible p (a+1) (n+d) z)
    (b:Prefix p (a+1) d z) (r:F) (nr:r≠0)
    (absent:∀ x<p^(a+1), load (a+1) d r z x=0)
    (chain:∀ t<k, Room p a (d+1+t) z) :
    ∃ w, Feasible p (a+1) n w ∧ ∀ t<k+1, Room p a t w := by
  induction d generalizing z with
  | zero =>
    refine ⟨z,h,?_⟩
    rintro (_|t) ht
    · exact ⟨r,nr,fun x hx => by rw [absent x hx];exact Nat.pow_pos (prime p).pos⟩
    simpa [add_comm 1] using chain t (by omega)
  | succ d ih =>
    have q := prefix_quiet h.lip b absent
    apply ih (h.cut q)
    · intro x hx y hy
      have e := b x hx y hy
      rw [pow_succ',cut_diff h.lip q hx hy] at e
      exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp e
    · intro x hx
      rw [←shift_load h.lip q d r hx]
      exact absent _ hx
    intro t ht
    obtain ⟨s,ns,small⟩ := chain t ht
    exact ⟨s,ns,fun x hx => by
      rw [←shift_load h.lip q _ _ hx,show d+1+t+1=d.succ+1+t by omega];exact small _ hx⟩

#print axioms Room.price
#print axioms Room.remove
end Torus.Pencil
