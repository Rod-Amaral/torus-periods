import TorusFiveFallCompress
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ}

omit [Fact p.Prime] in
theorem Feasible.raise_height (h : Feasible p a n z) {b:ℕ} (le:n≤b) :
    Feasible p a b z := by
  refine ⟨h.lip,?_⟩
  intro i hi j hj k hk ij ik jk L
  obtain ⟨r,s,l,t,u,v,w,f⟩ := L
  have dvd : ((p^n:ℕ):ℤ) ∣ ((p^b:ℕ):ℤ) := Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ le)
  exact h.free _ hi _ hj _ hk ij ik jk ⟨r,s,l,t,u,v.of_dvd dvd,w,f.of_dvd dvd⟩

def Separated (a d:ℕ) (z:ℕ→ℤ) (i l:F) (c:ℤ) :=
  ∀ x<p^a, ∀ y<p^a, z (put l y)-z (put i x) ≡ (p:ℤ)^d*c [ZMOD (p:ℤ)^(d+1)]

variable {i l:ZMod p} {c:ℤ}

theorem Separated.initial (s : Separated a d z i l c) (lip : Lip p z) :
    Prefix p a d (child z i) := by
  intro x hx y hy
  have v := (s y hy 0 (Nat.pow_pos (prime p).pos)).trans
    (s x hx 0 (Nat.pow_pos (prime p).pos)).symm
  rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_left,dy lip,pow_succ'] at v
  exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp v

theorem Separated.absent (s : Separated a d z i l c) (h : Feasible p (a+1) n z)
    (li : l≠i) (nc : (c:F)≠0) :
    ∃ r:F, ∀ x<p^a, load a d r (child z i) x=0 := by
  let r:F := (c:F)/(l-i)
  have nr : r≠0 := div_ne_zero nc (sub_ne_zero.mpr li)
  refine ⟨r,?_⟩
  intro x hx
  apply whole_branch h.free h.lip nr li hx
  intro y hy
  rw [matchAt,show 0+1+d=d+1 by omega,mul_assoc]
  apply (s x hx y hy).trans
  rw [pow_succ]
  apply Int.ModEq.mul_left'
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm

#print axioms Separated.initial
#print axioms Separated.absent
end Torus.Pencil
