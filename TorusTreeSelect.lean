import TorusTreeDescent

/-! Saturation supplies a Lipschitz transversal for every number of digits. -/
namespace Torus.Tree

variable {p a b k : ℕ} [Fact p.Prime] {f : Fin (2*p^a) → Point}

theorem choose_rows (cap : Cap (p^a) b f) (hk : k ≤ a) :
    ∃ g : ℕ → Fin (2*p^a), (∀ x : ℕ, (p:ℤ)^k ∣ (f (g x)).1-x) ∧
      ∀ j ≤ k, ∀ x y : ℕ, (p:ℤ)^j ∣ (y:ℤ)-x →
        (p:ℤ)^(j+1) ∣ (f (g y)).2-(f (g x)).2 := by
  induction k with
  | zero =>
    exact ⟨fun _ => ⟨0,Nat.mul_pos (by decide) (Nat.pow_pos (prime p).pos)⟩,
      by simp,by simp⟩
  | succ k ih =>
    obtain ⟨g,gx,gy⟩ := ih (by omega)
    have step (x : ℕ) := Shear.match_row (prime p) cap (g x) x (j:=k) hk (gx x)
    choose u ux uy using step
    refine ⟨fun x => u (x%p^(k+1)),?_,?_⟩
    · intro x
      have hh : (p:ℤ)^(k+1) ∣ (↑(x%p^(k+1)):ℤ)-x :=
        Digits.mod_nat.mpr (show x ≡ x%p^(k+1) [MOD p^(k+1)] from (Nat.mod_mod _ _).symm)
      simpa only [sub_add_sub_cancel] using dvd_add
        ((pow_dvd_pow _ hk).trans (ux (x%p^(k+1)))) hh
    · intro j hj x y h
      by_cases e : j = k+1
      · subst j
        have eq : x%p^(k+1) = y%p^(k+1) := Digits.mod_nat.mp h
        simp only [eq,sub_self,dvd_zero]
      have h' : (p:ℤ)^j ∣ (↑(y%p^(k+1)):ℤ)-↑(x%p^(k+1)) := by
        rw [Digits.mod_nat]
        unfold Nat.ModEq
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj),Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]
        exact Digits.mod_nat.mp h
      have de := pow_dvd_pow (p:ℤ) (show j+1 ≤ k+1 by omega)
      have v := dvd_add (de.trans (uy (y%p^(k+1)))) (gy j (by omega) _ _ h')
      rw [sub_add_sub_cancel] at v
      simpa only [sub_sub_sub_cancel_right] using dvd_sub v (de.trans (uy (x%p^(k+1))))

theorem transversal (cap : Cap (p^a) (p^(2*a)) f) : ∃ z, Graph p a z := by
  obtain ⟨g,gx,gy⟩ := choose_rows cap (le_refl a)
  have ex (x : ℕ) : (x:ℤ) ≡ (f (g x)).1 [ZMOD (p^a:ℕ)] := by
    rw [Int.modEq_iff_dvd,Nat.cast_pow]
    exact gx x
  have inj (x y : ℕ) (hx : x < p^a) (hy : y < p^a) (ne : x ≠ y) : g x ≠ g y := by
    intro e
    have q := ex x
    rw [e] at q
    exact ne ((Int.natCast_modEq_iff.mp (q.trans (ex y).symm)).eq_of_lt_of_lt hx hy)
  have d (x : ℕ) : (p:ℤ) ∣ (f (g x)).2 - (f (g 0)).2 := by
    simpa using gy 0 (Nat.zero_le _) 0 x (by simp)
  choose v hv using d
  let z (x : ℕ) := v (x%p^a)
  refine ⟨z,?_,?_⟩
  · intro j x y h
    by_cases le : a ≤ j
    · have eq : x%p^a = y%p^a := Digits.mod_nat.mp ((pow_dvd_pow _ le).trans h)
      simp [z,eq]
    have hj : j ≤ a := by omega
    have h' : (p:ℤ)^j ∣ (↑(y%p^a):ℤ)-↑(x%p^a) := by
      rw [Digits.mod_nat]
      unfold Nat.ModEq
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj),Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]
      exact Digits.mod_nat.mp h
    apply Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)
    unfold z
    rw [← pow_succ',mul_sub,← hv,← hv,sub_sub_sub_cancel_right]
    exact gy j hj _ _ h'
  · intro i hi j hj l hl ij il jl
    rintro ⟨r,s,t,u,rx,ry,sx,sy⟩
    simp only [pt,z,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hl,
      ← hv,sub_sub_sub_cancel_right] at ry sy
    exact cap _ _ _ (inj _ _ hi hj ij) (inj _ _ hi hl il) (inj _ _ hj hl jl)
      ⟨r,s,t,u,((ex j).sub (ex i)).symm.trans rx,ry,((ex l).sub (ex i)).symm.trans sx,sy⟩

theorem strict (ho : 2 < p) (ha : 2 ≤ a) : tau (p^a) (p^(2*a)) < 2*p^a := by
  apply lt_of_le_of_ne (tau_bound _ _)
  intro he
  have t := tau_spec (Nat.pow_pos (prime p).pos (n:=a)) (Nat.pow_pos (prime p).pos (n:=2*a))
  rw [he] at t
  obtain ⟨f,h⟩ := t
  obtain ⟨z,hz⟩ := transversal h
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [add_comm 2] at hz
  exact no_graph ho hz

#print axioms strict
end Torus.Tree
