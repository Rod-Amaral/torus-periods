import TorusTransferRows

/-! A full cap over a prime power supplies a product construction for arbitrary complements. -/
namespace Torus.Transfer
open Digits

variable {p a b k t : ℕ} [Fact p.Prime]

theorem localCap (ha : 0 < a) (full : tau (p^a) (p^b) = 2*p^a) (ht : t ≤ p^(k+1)) :
    ∃ f : Fin t × Fin (p^a) → Point, ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      Line (p^a) (p^(b+k)) (f i) (f j) (f l) →
      i.1 ≠ j.1 ∧ i.1 ≠ l.1 ∧ j.1 ≠ l.1 := by
  have hp := Tree.prime p
  have hab : a ≤ b := by
    have low := full_lower hp ha full
    unfold floorExp at low; split at low <;> omega
  have h := tau_spec (Nat.pow_pos hp.pos (n:=a)) (Nat.pow_pos hp.pos (n:=b))
  rw [full] at h
  obtain ⟨Q,hQ⟩ := h
  obtain ⟨g,gx,gy⟩ := Tree.choose_rows hQ (le_refl a)
  have project (x y : Fin (p^a)) (d : ℕ) (hd : d ≤ a)
      (e : (p:ℤ)^d ∣ (Q (g y)).1 - (Q (g x)).1) :
      (p:ℤ)^d ∣ (y.val:ℤ) - x.val := by
    have h := pow_dvd_pow (p:ℤ) hd
    convert dvd_add (dvd_sub e (h.trans (gx y))) (h.trans (gx x)) using 1
    ring
  have sep {x y : Fin (p^a)} (xy : x ≠ y) : ¬(p:ℤ)^a ∣ (Q (g y)).1 - (Q (g x)).1 :=
    fun d => xy (Fin.ext ((mod_nat.mp (project x y a le_rfl d)).eq_of_lt_of_lt x.isLt y.isLt))
  have inj {x y : Fin (p^a)} (xy : x ≠ y) : g x ≠ g y :=
    fun e => sep xy (by rw [e]; simp)
  let f (i : Fin t × Fin (p^a)) := tag p k (Q (g i.2)) i.1.val
  refine ⟨f,?_⟩
  have pair (i j l : Fin t × Fin (p^a)) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
      (h : Flat ((p:ℤ)^a) ((p:ℤ)^(b+k)) (f i) (f j) (f l)) : i.1 ≠ j.1 := by
    obtain ⟨i,x⟩ := i
    obtain ⟨j,y⟩ := j
    obtain ⟨l,z⟩ := l
    change i ≠ j
    intro e
    subst j
    have xy : x ≠ y := fun e => ij (Prod.ext rfl e)
    by_cases q : i = l
    · subst l
      exact hQ _ _ _ (inj xy) (inj (show x ≠ z from fun e => il (Prod.ext rfl e)))
        (inj (show y ≠ z from fun e => jl (Prod.ext rfl e))) (one_label (k:=k) (i:=i.val) h)
    · apply two_labels (A:=Q (g x)) (B:=Q (g y)) (C:=Q (g z)) hab ha
        (i.isLt.trans_le ht) (l.isLt.trans_le ht) (fun e => q (Fin.ext e)) (sep xy) _ _ h
      · simpa only [zero_add,pow_one] using gy 0 (Nat.zero_le _) x z (by simp)
      · intro d hd e
        exact gy d hd.le x y (project x y d hd.le e)
  intro i j l ij il jl line
  obtain ⟨u,v,r,s,hx,hy,hz,hw⟩ := line
  simp only [Int.natCast_pow] at hx hy hz hw
  have h : Flat ((p:ℤ)^a) ((p:ℤ)^(b+k)) (f i) (f j) (f l) :=
    ⟨u*r,u*s,v*r,v*s,hx.symm,hy.symm,hz.symm,hw.symm,by ring⟩
  exact ⟨pair i j l ij il jl h, pair i l j il ij jl.symm h.swap,
    pair j l i jl ij.symm il.symm h.rotate⟩

theorem product (r s a b k : ℕ) (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (h : Nat.Coprime (r * s) p) (ht : tau r s ≤ p^(k+1)) (full : tau (p^a) (p^b) = 2*p^a) :
    tau (r * p^a) (s * p^(b+k)) = p^a * tau r s := by
  have hp := Tree.prime p
  have hc := (h.pow_right a).mul_right (h.pow_right (b+k))
  have hm := Nat.mul_pos hr (Nat.pow_pos hp.pos (n := a))
  have hn := Nat.mul_pos hs (Nat.pow_pos hp.pos (n := b+k))
  apply le_antisymm
  · obtain ⟨t, hcap, hle⟩ :=
      upper hr hs (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) hc (tau_spec hm hn)
    exact hle.trans (Nat.mul_le_mul_left _ (le_tau hr hcap))
  · obtain ⟨g, hg⟩ := tau_spec hr hs
    obtain ⟨f, hf⟩ := localCap ha full ht
    let e := (Fintype.equivFinOfCardEq (α := Fin (tau r s) × Fin (p^a))
      (n := p^a * tau r s) (by simp [Nat.mul_comm])).symm
    have lift (i : Fin (p^a * tau r s)) := glue hc (g (e i).1) (f (e i))
    let F (i) := Classical.choose (lift i)
    apply le_tau hm
    refine ⟨F, ?_⟩
    intro i j k hij hik hjk hl
    obtain ⟨hi₁, hi₂, hi₃, hi₄⟩ := Classical.choose_spec (lift i)
    obtain ⟨hj₁, hj₂, hj₃, hj₄⟩ := Classical.choose_spec (lift j)
    obtain ⟨hk₁, hk₂, hk₃, hk₄⟩ := Classical.choose_spec (lift k)
    obtain ⟨h₁, h₂⟩ := (split hc _ _ _).mp hl
    obtain ⟨hij', hik', hjk'⟩ :=
      hf _ _ _ (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk)
        (line_congr hi₃ hi₄ hj₃ hj₄ hk₃ hk₄ h₂)
    exact hg _ _ _ hij' hik' hjk' (line_congr hi₁ hi₂ hj₁ hj₂ hk₁ hk₂ h₁)

#print axioms product

end Torus.Transfer
