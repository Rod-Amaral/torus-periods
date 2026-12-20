import TorusCRT
import Mathlib.Data.Fintype.Pi

/-!
# Toric lines as a union of kernels

For L = lcm(m,n), use all pairs i,j modulo L with gcd(i,j,L)=1.
A triple lies on a line exactly when one such pair gives the same
linear relation j(B-A) = i(C-A) in both coordinates.
-/

namespace Torus.Relations

variable {m n L : ℕ}

def red (h : 0 < L) (x : ℤ) : Fin L :=
  ⟨(x % L).toNat, by
    have := Int.emod_lt_of_pos x (show (0:ℤ) < L by omega)
    omega⟩

theorem red_eq (h : 0 < L) (x : ℤ) : (↑(red h x).val : ℤ) ≡ x [ZMOD L] := by
  simp only [red, Int.ModEq, Int.toNat_of_nonneg
    (Int.emod_nonneg x (show (L:ℤ) ≠ 0 by omega)), Int.emod_emod]

private theorem primitive (i j : ℤ) :
    ∃ g x y r s : ℤ, i = g*x ∧ j = g*y ∧ x*r + y*s = 1 := by
  by_cases h : i.gcd j = 0
  · obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp h
    exact ⟨0,1,0,1,0,by simp,by simp,by simp⟩
  obtain ⟨x,hx⟩ := Int.gcd_dvd_left i j
  obtain ⟨y,hy⟩ := Int.gcd_dvd_right i j
  refine ⟨↑(i.gcd j),x,y,i.gcdA j,i.gcdB j,hx,hy,?_⟩
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr h : (i.gcd j : ℤ) ≠ 0)
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← hx, ← hy, mul_one]
  exact (Int.gcd_eq_gcd_ab i j).symm

def dirs (L : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter fun z => Nat.gcd (Nat.gcd z.1.val z.2.val) L = 1

private theorem dir_iff {i j : Fin L} :
    (i,j) ∈ dirs L ↔ ∃ r s : ℤ, ↑i.val*r + ↑j.val*s ≡ 1 [ZMOD L] := by
  simp only [dirs, Finset.mem_filter, Finset.mem_univ, true_and]
  let g := Nat.gcd i.val j.val
  change Nat.gcd g L = 1 ↔ _
  constructor
  · intro h
    refine ⟨Nat.gcdA i.val j.val * g.gcdA L, Nat.gcdB i.val j.val * g.gcdA L, ?_⟩
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← Nat.gcd_eq_gcd_ab]
    have e := Nat.gcd_eq_gcd_ab g L
    rw [h, Nat.cast_one] at e
    exact Int.modEq_iff_dvd.mpr ⟨g.gcdB L, by change 1 - (g:ℤ)*_ = _; exact sub_eq_iff_eq_add'.mpr e⟩
  · rintro ⟨r,s,h⟩
    have d := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left g L)
    have hi := d.trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left i.val j.val))
    have hj := d.trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right i.val j.val))
    have hd := (h.of_dvd (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right g L))).dvd_iff.mp
      (dvd_add (dvd_mul_of_dvd_left hi r) (dvd_mul_of_dvd_left hj s))
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp (by simpa using hd : (↑(g.gcd L):ℤ) ∣ ↑(1:ℕ)))

private theorem rebuild {x z i j r s d : ℤ} (h : i*r+j*s ≡ 1 [ZMOD d])
    (e : j*x ≡ i*z [ZMOD d]) : x ≡ i*(r*x+s*z) [ZMOD d] := by
  calc
    x = 1*x := (one_mul _).symm
    _ ≡ (i*r+j*s)*x [ZMOD d] := h.symm.mul_right x
    _ = i*r*x+s*(j*x) := by ring
    _ ≡ i*r*x+s*(i*z) [ZMOD d] := (e.mul_left s).add_left _
    _ = i*(r*x+s*z) := by ring

def rel (d : ℕ) (u : Fin L × Fin L) (x y z : ℤ) : Prop :=
  (u.2.val:ℤ)*(y-x) ≡ (u.1.val:ℤ)*(z-x) [ZMOD d]

theorem line_iff (hm : 0 < m) (hn : 0 < n) (A B C : Point) :
    Line m n A B C ↔ ∃ u ∈ dirs (m.lcm n), rel m u A.1 B.1 C.1 ∧ rel n u A.2 B.2 C.2 := by
  have dm := Int.ofNat_dvd.mpr (Nat.dvd_lcm_left m n)
  have dn := Int.ofNat_dvd.mpr (Nat.dvd_lcm_right m n)
  constructor
  · rintro ⟨i,j,u,v,hx,hy,hz,hw⟩
    obtain ⟨g,x,y,r,s,hi,hj,he⟩ := primitive i j
    have hl := Nat.lcm_pos hm hn
    refine ⟨(red hl x, red hl y),dir_iff.mpr ⟨r,s,?_⟩,?_,?_⟩
    · exact (((red_eq hl x).mul_right r).add ((red_eq hl y).mul_right s)).trans
        (he ▸ Int.ModEq.refl _)
    · exact (((red_eq hl y).of_dvd dm).mul hx).trans
        (by rw [hi, show y*(g*x*u) = x*(g*y*u) by ring]
            exact (((red_eq hl x).of_dvd dm).mul (hj ▸ hz : C.1-A.1 ≡ g*y*u [ZMOD m])).symm)
    · exact (((red_eq hl y).of_dvd dn).mul hy).trans
        (by rw [hi, show y*(g*x*v) = x*(g*y*v) by ring]
            exact (((red_eq hl x).of_dvd dn).mul (hj ▸ hw : C.2-A.2 ≡ g*y*v [ZMOD n])).symm)
  · rintro ⟨⟨i,j⟩,hd,hx,hy⟩
    obtain ⟨r,s,h⟩ := dir_iff.mp hd
    have h' : (j.val:ℤ)*s + (i.val:ℤ)*r ≡ 1 [ZMOD m.lcm n] := by rw [add_comm]; exact h
    refine ⟨↑i.val,↑j.val,r*(B.1-A.1)+s*(C.1-A.1),r*(B.2-A.2)+s*(C.2-A.2),
      rebuild (h.of_dvd dm) hx,rebuild (h.of_dvd dn) hy,?_,?_⟩
    · rw [add_comm (r*_)]
      exact rebuild (h'.of_dvd dm) (Int.ModEq.symm hx)
    · rw [add_comm (r*_)]
      exact rebuild (h'.of_dvd dn) (Int.ModEq.symm hy)

end Torus.Relations
