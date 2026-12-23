import TorusFiveResCard

/-! A small vertical fibre must have constant multiplicity along the
prime direction whose quotient admits fewer than the next prime. -/
namespace Torus.Shear
open Finset
variable {m n r : ℕ}

theorem separate_low {r : ℕ} {t u : Finset ℕ} (ht : t ⊆ m.primeFactors.erase r)
    (hu : u ⊆ m.primeFactors.erase r) (rd : r ∣ m) (rp : r.Prime)
    (tn : t.Nonempty) {i j : ℕ} (ij : j < i) (hi : ∀ p ∈ m.primeFactors.erase r, i < p) :
    ¬stride m r ∣ displacement m t i - displacement m u j := by
  intro div
  obtain ⟨p,hp⟩ := tn
  have ⟨pr,pmem⟩ := mem_erase.mp (ht hp)
  obtain ⟨d,nd,cover⟩ := isolator pmem
  have ddiv : (m:ℤ) ∣ (d:ℤ)*(displacement m t i - displacement m u j) := by
    have dvd : r ∣ d := cover r (Nat.mem_primeFactors.mpr ⟨rp,rd,(Nat.mem_primeFactors.mp pmem).2.2⟩) pr.symm
    have eq : (m:ℤ) = r*stride m r := by rw [stride,← Nat.cast_mul,Nat.mul_div_cancel' rd]
    exact eq.symm ▸ (mul_dvd_mul (Int.ofNat_dvd.mpr dvd) div)
  have h := dvd_sub ddiv
    (dvd_sub (isolate cover (ht.trans (erase_subset _ _)) i) (isolate cover (hu.trans (erase_subset _ _)) j))
  rw [ite_eq_left hp] at h
  obtain ⟨pp,pd,pm⟩ := Nat.mem_primeFactors.mp pmem
  let z : ℕ := if p ∈ u then j else 0
  have eq : (if p ∈ u then (j:ℤ) else 0) = (z:ℤ) := by simp [z]
  have zi : z < i := by unfold z;split <;> omega
  have e : (m:ℤ) ∣ stride m p*(↑(d*(i-z)):ℤ) := by
    rw [eq] at h
    rw [Nat.cast_mul,Nat.cast_sub zi.le]
    convert h using 1
    ring
  have str : stride m p*(p:ℤ) = m := by
    rw [stride,← Nat.cast_mul,Nat.div_mul_cancel pd]
  have nz : stride m p ≠ 0 :=
    Int.ofNat_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero pm) pd) pp.pos).ne'
  have di : p ∣ d*(i-z) := by
    apply Int.ofNat_dvd.mp
    apply Int.dvd_of_mul_dvd_mul_left nz
    rw [str]
    exact e
  have le := hi p (ht hp)
  have := Nat.eq_zero_of_dvd_of_lt ((pp.dvd_mul.mp di).resolve_left nd) (by omega)
  omega


theorem difference_escape (hm : 1 < m) (f : Fin (2*m) → Point) (cap : Cap m n f)
    (x y v : ℤ) (hv : stride m r ∣ v)
    (hne : count m f x y ≠ count m f (x+v) y) (k : ℕ) :
    ∃ t ⊆ m.primeFactors.erase r, t.Nonempty ∧
      count m f (x+displacement m t k) y ≠ count m f (x+displacement m t k+v) y := by
  let G (i : Fin (2*m)) (a : ℤ) := charge m ((f i).1-a) ((f i).2-y)
  let F (i : Fin (2*m)) (a : ℤ) := G i a - G i (a+v)
  have diff (a) : (∑ i, F i a ≠ 0) ↔ count m f a y ≠ count m f (a+v) y := by
    have mp : (m:ℤ) ≠ 0 := by omega
    have pos := Nat.zero_lt_of_lt hm
    simp only [F,G,sum_sub_distrib,charge_mass pos f cap,ne_eq,sub_eq_zero,
      mul_right_inj' mp,Nat.cast_inj]
  obtain ⟨b,hb⟩ := hv
  let u (p : ℕ) := if p = r then b else (k:ℤ)
  have per (i) : (∀ a, F i a = 0) ∨ ∃ p ∈ m.primeFactors.erase r,
      ∀ a, F i (a+stride m p*(k:ℤ)) = F i a := by
    obtain ⟨p,hp,he⟩ := charge_period hm (f i).1 ((f i).2-y) u
    by_cases ne : p = r
    · subst p
      left
      have hh (a) : G i (a+v) = G i a := by simpa [G,hb,u] using he a
      intro a
      rw [show F i a = G i a - G i (a+v) from rfl,hh,sub_self]
    right
    have hh (a) : G i (a+stride m p*(k:ℤ)) = G i a := by simpa [G,u,ne] using he a
    refine ⟨p,mem_erase.mpr ⟨ne,hp⟩,fun a => ?_⟩
    simp only [F,add_right_comm a (stride m p*(k:ℤ)) v,hh]
  obtain ⟨t,ht,tn,nz⟩ := escape _ _ F x per ((diff x).mpr hne)
  exact ⟨t,ht,tn,(diff _).mp nz⟩

#print axioms separate_low
#print axioms difference_escape
end Torus.Shear
