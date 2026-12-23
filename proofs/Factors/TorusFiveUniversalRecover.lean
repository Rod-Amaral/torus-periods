import TorusFiveUniversalProgression
namespace Torus.Ovals
open Extension
variable {m n p q r s a b T : ℕ}

theorem OnProgression.reduce (h : OnProgression m p T) (hm : 1<m) (hp : p.Prime)
    (ht : 0<T) (large : 2*m<p) : Detects m p T := by
  intro n hn cn
  let M := p*T
  have pos : 0<M := Nat.mul_pos hp.pos ht
  have size := hm.trans_le (Nat.le_mul_of_pos_right _ hp.pos)
  have hg := Nat.gcd_pos_of_pos_left M hn
  have cg := cn.of_dvd_right (Nat.gcd_dvd_left n M)
  have eq : n.gcd M = n.gcd T := cn.gcd_mul_left_cancel_right T
  rw [←eq]
  apply le_antisymm _
    (mono_height size (Nat.mul_pos hg hp.pos) (Nat.mul_dvd_mul_right (Nat.gcd_dvd_left _ _) p))
  have times (k : ℕ) :
      tau (m*p) ((n.gcd M + M*k)*p) = tau (m*p) (n.gcd M*p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have co : p.Coprime (n.gcd M+M*k) := by
        have v : n.gcd M+M*k ≡ n.gcd M [MOD p] := by
          rw [show M*k=T*k*p by unfold M;ring]
          exact (Nat.modEq_add_mul_modulus_iff.mpr (Nat.ModEq.refl _)).symm
        rw [Nat.Coprime,Nat.gcd_comm,v.gcd_eq,Nat.gcd_comm]
        exact cg
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (h.move hm hp large (Nat.add_pos_left hg _) co).trans ih
  obtain ⟨x,hx,hg'⟩ := Nat.chineseRemainder' (n:=n) (m:=M)
    (show 0 ≡ Nat.gcd n M [MOD Nat.gcd n M] from Nat.modulus_modEq_zero.symm)
  have he : Nat.gcd n M ≡ x + n*M [MOD M] := Nat.modEq_add_mul_modulus_iff.mpr hg'.symm
  have le : Nat.gcd n M ≤ x+n*M := by
    have := Nat.le_of_dvd hn (Nat.gcd_dvd_left n M)
    have := Nat.le_mul_of_pos_right n pos
    omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' le).mp he
  have hd : n ∣ x + n*M :=
    Nat.dvd_add (Nat.modEq_zero_iff_dvd.mp hx) (Nat.dvd_mul_right _ _)
  rw [show x+n*M = Nat.gcd n M + M*k by omega] at hd
  exact (mono_height size (Nat.mul_pos hn hp.pos)
    (Nat.mul_dvd_mul_right hd p)).trans_eq (times k)

theorem progression_iff (hm : 1<m) (hp : p.Prime) (ht : 0<T)
    (large : 2*m<p) (range : ∀ q ∈ m.primeFactors, Linear.Range q p) :
    OnProgression m p T ↔ SetPeriod (m*p) (T*p^2) := by
  refine ⟨fun h => (single_layer hm hp ht large range).mpr (h.reduce hm hp ht large),?_⟩
  intro per k
  rw [setPeriod_iff (hm.trans_le (Nat.le_mul_of_pos_right _ hp.pos))] at per
  rw [show p+p^2*(k+T)=p+p^2*k+T*p^2 by ring]
  exact per.2 _ (Nat.add_pos_left hp.pos _)

theorem progression_dvd (hm : 1<m) (hp : p.Prime) (ht : 0<T)
    (large : 2*m<p) (range : ∀ q ∈ m.primeFactors, Linear.Range q p) :
    OnProgression m p T ↔ middle m p ∣ T := by
  rw [progression_iff hm hp ht large range,
    period_iff_formula_dvd (hm.trans_le (Nat.le_mul_of_pos_right _ hp.pos)),
    (middle_spec hm hp large).2.2, and_iff_right (Nat.mul_pos ht (Nat.pow_pos hp.pos)),
    mul_dvd_mul_iff_right (pow_ne_zero 2 hp.ne_zero)]

theorem progression_least (hm : 1<m) (hp : p.Prime)
    (large : 2*m<p) (range : ∀ q ∈ m.primeFactors, Linear.Range q p) :
    IsLeast {T : ℕ | 0<T ∧ OnProgression m p T} (exactFormula (m*p)/p^2) := by
  have pos := (middle_spec hm hp large).1
  exact ⟨⟨pos,(progression_dvd hm hp pos large range).mpr dvd_rfl⟩,
    fun T h => Nat.le_of_dvd h.1 ((progression_dvd hm hp h.1 large range).mp h.2)⟩

#print axioms progression_iff
#print axioms progression_dvd
#print axioms progression_least
end Torus.Ovals
