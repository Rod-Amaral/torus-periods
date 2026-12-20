import TorusFiveHeights
import TorusFloor

/-! Restrictions and vertical compression at arbitrary prime-power heights. -/
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}

theorem index_floor (p : ℕ) [Fact p.Prime] (ha : 0 < a) :
    floorExp p a ≤ heightIndex p a :=
  full_lower (prime p) ha ((power_full_iff (prime p) ha).mpr le_rfl)

theorem index_le (p : ℕ) [Fact p.Prime] (ha : 0 < a) : a ≤ heightIndex p a := by
  have := index_floor p ha
  unfold floorExp at this
  split at this <;> omega

theorem attained (p : ℕ) [Fact p.Prime] (ha : 0 < a) :
    ∃ z, Feasible p a (heightIndex p a) z :=
  (feasible_iff ha (index_le p ha)).mpr le_rfl

theorem Feasible.restrict (h : Feasible p (a+1) (n+1) z) (i : ZMod p) :
    Feasible p a n (child z i) := by
  refine ⟨Lip.sub h.lip i,?_⟩
  intro x hx y hy u hu xy xu yu
  rintro ⟨r,s,l,t,rx,ry,sx,sy⟩
  have inj : Function.Injective (put i) := by
    intro x y he
    simpa only [put_div] using congrArg (fun n => n / p) he
  apply h.free _ (put_lt i hx) _ (put_lt i hy) _ (put_lt i hu) (inj.ne xy) (inj.ne xu) (inj.ne yu)
  have hor (v : ℕ) (b : ℤ)
      (e : (v:ℤ)-x ≡ b*l [ZMOD (p^a:ℕ)]) :
      (put i v:ℤ)-put i x ≡ b*(p*l) [ZMOD (p^(a+1):ℕ)] := by
    rw [dx,pow_succ' p a,Nat.cast_mul,mul_left_comm b]
    exact e.mul_left'
  have ver (v : ℕ) (b : ℤ)
      (e : (p:ℤ)*child z i v-p*child z i x ≡ b*t [ZMOD (p^n:ℕ)]) :
      (p:ℤ)*z (put i v)-p*z (put i x) ≡ b*(p*t) [ZMOD (p^(n+1):ℕ)] := by
    rw [← mul_sub] at e
    rw [← mul_sub,dy h.lip,pow_succ' p n,Nat.cast_mul,mul_left_comm b]
    exact e.mul_left'
  exact ⟨r,s,p*l,p*t,hor _ _ rx,ver _ _ ry,hor _ _ sx,ver _ _ sy⟩

theorem Feasible.compress (h : Feasible p (a+1) (n+2) z) (i : ZMod p) (q : Quiet p a (child z i)) :
    Feasible p a n (nextGraph p a z i) := by
  have hc : Lip p (child z i) := Lip.sub h.lip i
  let w := nextGraph p a z i
  refine ⟨cut_lip hc q,?_⟩
  intro x hx y hy u hu xy xu yu
  rintro ⟨r,s,l,t,rx,ry,sx,sy⟩
  have inj : Function.Injective (put i) := by
    intro x y he
    simpa only [put_div] using congrArg (fun n => n / p) he
  apply h.free _ (put_lt i hx) _ (put_lt i hy) _ (put_lt i hu) (inj.ne xy) (inj.ne xu) (inj.ne yu)
  have hor (v : ℕ) (b : ℤ)
      (e : (v:ℤ)-x ≡ b*l [ZMOD (p^a:ℕ)]) :
      (put i v:ℤ)-put i x ≡ b*(p*l) [ZMOD (p^(a+1):ℕ)] := by
    rw [dx,pow_succ' p a,Nat.cast_mul,mul_left_comm b]
    exact e.mul_left'
  have ver (v : ℕ) (hv : v < p^a) (b : ℤ)
      (e : (p:ℤ)*w v-p*w x ≡ b*t [ZMOD (p^(n):ℕ)]) :
      (p:ℤ)*z (put i v)-p*z (put i x) ≡ b*(p^2*t) [ZMOD (p^(n+2):ℕ)] := by
    rw [← mul_sub] at e
    rw [← mul_sub,dy h.lip,cut_diff hc q hx hv,
      show n+2=2+n by omega,pow_add,Nat.cast_mul,Nat.cast_pow,
      ← mul_assoc (p:ℤ) p,← sq,mul_left_comm b]
    exact e.mul_left'
  exact ⟨r,s,p*l,p^2*t,hor _ _ rx,ver _ hy _ ry,hor _ _ sx,ver _ hu _ sy⟩

theorem index_grows (p : ℕ) [Fact p.Prime] (ha : 0 < a) :
    heightIndex p a + 1 ≤ heightIndex p (a+1) := by
  have lo : a+1 ≤ heightIndex p (a+1) := index_le p (Nat.succ_pos a)
  obtain ⟨z,hz⟩ := attained p (by omega : 0 < a+1)
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show heightIndex p (a+1) ≠ 0 by omega)
  rw [eq] at hz lo ⊢
  have := (feasible_iff ha (by omega : a ≤ n)).mp ⟨_,hz.restrict 0⟩
  omega

#print axioms index_grows
#print axioms Feasible.compress
end Torus.Pencil
