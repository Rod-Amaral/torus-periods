import TorusFiveRestrictions

/-! A least-height graph uses every unit direction to capacity somewhere. -/
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}

theorem Feasible.cut (h : Feasible p a (n+1) z) (q : Quiet p a z) :
    Feasible p a n (Torus.Tree.cut p a z) := by
  let w := Torus.Tree.cut p a z
  refine ⟨cut_lip h.lip q,?_⟩
  intro x hx y hy u hu xy xu yu
  rintro ⟨r,s,l,t,rx,ry,sx,sy⟩
  have ver (v : ℕ) (hv : v < p^a) (b : ℤ)
      (e : (p:ℤ)*w v-p*w x ≡ b*t [ZMOD (p^(n):ℕ)]) :
      (p:ℤ)*z v-p*z x ≡ b*(p*t) [ZMOD (p^(n+1):ℕ)] := by
    rw [← mul_sub] at e
    rw [← mul_sub,cut_diff h.lip q hx hv,pow_succ',Nat.cast_mul,mul_left_comm b]
    exact e.mul_left'
  exact h.free _ hx _ hy _ hu xy xu yu ⟨r,s,l,p*t,rx,ver _ hy _ ry,sx,ver _ hu _ sy⟩

theorem minimum_active (ha : 0 < a) (high : a < heightIndex p a)
    (h : Feasible p a (heightIndex p a) z) : ¬Quiet p a z := by
  intro q
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show heightIndex p a ≠ 0 by omega)
  rw [eq] at h high
  have lower := (feasible_iff ha (by omega : a ≤ n)).mp ⟨_,h.cut q⟩
  omega

theorem index_high (p : ℕ) [Fact p.Prime] (ha : 1 < a) : a < heightIndex p a := by
  have := index_floor p (by omega : 0 < a)
  unfold floorExp at this
  split at this <;> omega

theorem minimum_fill (ha : 0 < a)
    (h : Feasible p (a+1) (heightIndex p (a+1)) z) {r : ZMod p} (hr : r ≠ 0) :
    ∃ x < p^(a+1), load (a+1) 0 r z x = p^a := by
  by_contra! hn
  apply minimum_active (by omega : 0 < a+1) (index_high p (by omega)) h
  apply spare h.lip (limited h.free) hr
  intro x hx
  exact lt_of_le_of_ne (load_any h.free hx hr) (hn x hx)

theorem tight_flat (ha : 1 < a) (h : Feasible p (a+1) (heightIndex p a + 1) z) :
    ¬Active (root p z) := by
  intro act
  apply minimum_active (by omega : 0 < a) (index_high p ha) (h.restrict 0)
  exact no_second h.lip h.free act 0

#print axioms minimum_fill
#print axioms tight_flat
end Torus.Pencil
