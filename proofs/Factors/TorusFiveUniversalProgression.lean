import TorusFiveUniversalLayer
namespace Torus.Ovals
open Extension
variable {m n p q r s a b T : ℕ}

noncomputable def middle (m p : ℕ) := exactFormula (m*p) / p^2

theorem middle_spec (hm : 1<m) (hp : p.Prime) (large : 2*m<p) :
    0<middle m p ∧ p.Coprime (middle m p) ∧ exactFormula (m*p)=middle m p*p^2 := by
  let d := ∏ q ∈ m.primeFactors, q ^ exponent (m*p) q
  have ed : exactFormula (m*p) = p^2 * d := Extension.product (by omega) hp large
  have e : middle m p=d := by rw [middle,ed,Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
  rw [e]
  refine ⟨?_,?_,ed.trans (mul_comm _ _)⟩
  · exact Finset.prod_pos fun q hq => Nat.pow_pos (Nat.mem_primeFactors.mp hq).1.pos
  unfold d
  apply Finset.prod_induction _ (p.Coprime) (fun _ _ h g => h.mul_right g) (Nat.coprime_one_right _)
  intro q hq
  exact ((Nat.coprime_of_lt_prime (by omega : m≠0) (by omega) hp).of_dvd_right
    (Nat.mem_primeFactors.mp hq).2.1).pow_right _

/-- Heights in one arithmetic progression, starting with the height p. -/
def OnProgression (m p T : ℕ) :=
  ∀ k : ℕ, tau (m*p) (p+p^2*(k+T)) = tau (m*p) (p+p^2*k)

theorem Detects.congr (d : Detects m p T) (hn : 0<n) (cn : p.Coprime n)
    (hs : 0<s) (cs : p.Coprime s) (h : n ≡ s [MOD T]) :
    tau (m*p) (n*p) = tau (m*p) (s*p) := by
  rw [d _ hn cn,d _ hs cs,h.gcd_eq]

theorem OnProgression.move (h : OnProgression m p T) (hm : 1<m) (hp : p.Prime)
    (large : 2*m<p) (hn : 0<n) (cn : p.Coprime n) :
    tau (m*p) ((n+p*T)*p) = tau (m*p) (n*p) := by
  obtain ⟨_,co,e⟩ := middle_spec hm hp large
  have per := (formula_period (m*p) (hm.trans_le (Nat.le_mul_of_pos_right _ hp.pos))).1.1
  rw [e] at per
  have d := detects_of_period hm hp per
  obtain ⟨x,hx,he⟩ := Nat.chineseRemainder co 1 n
  have pos : 0<x := by
    by_contra! no
    rw [show x=0 by omega] at hx
    have := hx.gcd_eq
    rw [Nat.gcd_zero_left,Nat.gcd_one_left] at this
    exact hp.ne_one this
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (show 1≤x by omega)).mp hx.symm
  have eq : x=1+p*k := by omega
  have a : p.Coprime x := by rw [Nat.Coprime,Nat.gcd_comm,hx.gcd_eq,Nat.gcd_one_left]
  have add {y : ℕ} (cy : p.Coprime y) : p.Coprime (y+p*T) := by
    have e : y+p*T ≡ y [MOD p] := by
      rw [mul_comm p T]
      exact (Nat.modEq_add_mul_modulus_iff.mpr (Nat.ModEq.refl _)).symm
    rw [Nat.Coprime,Nat.gcd_comm,e.gcd_eq,Nat.gcd_comm]
    exact cy
  rw [←d.congr pos a hn cn he,←d.congr (Nat.add_pos_left pos _) (add a)
      (Nat.add_pos_left hn _) (add cn) (he.add_right (p*T)),eq]
  convert h k using 2 <;> ring

#print axioms middle_spec
#print axioms OnProgression.move
end Torus.Ovals
