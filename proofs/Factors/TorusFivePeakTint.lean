import TorusFivePeakRoom
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d k:ℕ} {i l:ZMod p} {c:ℤ}

theorem Separated.extend (ha:0<a) (s:Separated (a+1) d z i l c)
    (h:Feasible p (a+2) n z) (li:l≠i) (nc:(c:F)≠0)
    (chain:∀ t<k, Room p a (d+1+t) (child z i)) :
    heightIndex p (a+1)+d+2+k≤n := by
  by_contra! no
  obtain ⟨r,nr,ar⟩ := s.absent_nonzero h li nc
  have g := h.raise_height (b:=heightIndex p (a+1)+k+d+1) (by omega)
  obtain ⟨w,hw,more⟩ := Room.remove (g.restrict i) (s.initial h.lip) r nr ar chain
  have := Room.price ha hw more
  omega

def Tint (p a d:ℕ) (z:ℕ→ℤ) (f:ℕ→ZMod p) :=
  ∀ x<p^a, ∀ y<p^a,
    z y-z x ≡ (p:ℤ)^d*((f y).val-(f x).val : ℤ) [ZMOD (p:ℤ)^(d+1)]

variable {f:ℕ→ZMod p}

theorem Prefix.tint (b:Prefix p a d z) : ∃ f, Tint p a d z f := by
  let w (x:ℕ) := (z x-z 0)/(p:ℤ)^d
  have rep (x:ℕ) (hx:x<p^a) : (p:ℤ)^d*w x=z x-z 0 :=
    Int.mul_ediv_cancel' (b _ (Nat.pow_pos (prime p).pos) _ hx)
  refine ⟨fun x => (w x:F),?_⟩
  intro x hx y hy
  rw [show z y-z x=(p:ℤ)^d*(w y-w x) by rw [mul_sub,rep y hy,rep x hx];ring,pow_succ]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp

theorem Tint.down (v:Tint p (a+1) (d+1) z f) (lip:Lip p z) (i:F) :
    Tint p a d (child z i) (f ∘ put i) := by
  intro x hx y hy
  have h := v _ (put_lt i hx) _ (put_lt i hy)
  rw [dy lip,pow_succ' _ (d+1),pow_succ' _ d,mul_assoc] at h
  rw [pow_succ' _ d]
  exact Int.ModEq.mul_left_cancel' (Int.natCast_ne_zero.mpr (prime p).ne_zero) h

theorem Tint.price (ha:0<a) (v:Tint p (a+2) d z f) (h:Feasible p (a+2) n z)
    {A B:F} (ne:A≠B) (li:l≠i)
    (fix:∀ x<p^(a+1), f (put i x)=A) (alt:∀ y<p^(a+1), f (put l y)=B)
    (chain:∀ t<k, Room p a (d+1+t) (child z i)) :
    heightIndex p (a+1)+d+2+k≤n := by
  have s : Separated (a+1) d z i l (B.val-A.val) := by
    intro x hx y hy
    simpa only [fix x hx,alt y hy] using v _ (put_lt i hx) _ (put_lt l hy)
  apply s.extend ha h li _ chain
  simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact sub_ne_zero.mpr ne.symm

#print axioms Tint.price
end Torus.Pencil
