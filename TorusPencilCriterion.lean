import TorusPencilReduction

/-! A precise graph criterion for the lower bound at every odd prime power. -/
namespace Torus.Pencil
open Torus.Tree Torus.Transfer Digits
variable {p a : ℕ} [Fact p.Prime] {z : ℕ → ℤ}

theorem double_graph (ha : 0 < a) (hz : Critical p a z) :
    tau (p^a) (p^(2*a+1)) = 2*p^a := by
  let b := 2*a+1
  let Q (x : Fin (p^a)) := pt p z x.val
  let f (i : Fin 2 × Fin (p^a)) := tag p 0 (Q i.2) i.1.val
  have pair (i j l : Fin 2 × Fin (p^a)) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
      (h : Digits.Flat ((p:ℤ)^a) ((p:ℤ)^b) (f i) (f j) (f l)) : i.1 ≠ j.1 := by
    obtain ⟨i,x⟩ := i
    obtain ⟨j,y⟩ := j
    obtain ⟨l,u⟩ := l
    change i ≠ j
    intro e
    subst j
    have xy : x ≠ y := fun e => ij (Prod.ext rfl e)
    by_cases q : i = l
    · subst l
      exact hz.free _ x.isLt _ y.isLt _ u.isLt (fun e => xy (Fin.ext e))
        (fun e => il (Prod.ext rfl (Fin.ext e))) (fun e => jl (Prod.ext rfl (Fin.ext e)))
        (one_label (b:=b) (k:=0) (i:=i.val) (A:=Q x) (B:=Q y) (C:=Q u) h)
    have ht : 2 ≤ p^(0+1) := by simpa using (prime p).two_le
    apply two_labels (b:=b) (k:=0) (A:=Q x) (B:=Q y) (C:=Q u)
      (by unfold b;omega) ha (i.isLt.trans_le ht) (l.isLt.trans_le ht)
      (fun e => q (Fin.ext e)) _ _ _ h
    · intro hd
      exact xy (Fin.ext ((mod_nat.mp hd).eq_of_lt_of_lt x.isLt y.isLt))
    · simp only [Q,Torus.Tree.pt,← mul_sub]
      exact dvd_mul_right _ _
    · intro d _ hd
      simp only [Q,Torus.Tree.pt,← mul_sub,pow_succ']
      exact mul_dvd_mul_left _ (hz.lip hd)
  have hc : Cap (p^a) (p^b) f := by
    intro i j l ij il jl line
    obtain ⟨u,v,r,s,hx,hy,hz',hw⟩ := line
    simp only [Int.natCast_pow] at hx hy hz' hw
    have h : Digits.Flat ((p:ℤ)^a) ((p:ℤ)^b) (f i) (f j) (f l) :=
      ⟨u*r,u*s,v*r,v*s,hx.symm,hy.symm,hz'.symm,hw.symm,by ring⟩
    have d := pair i j l ij il jl h
    have e := pair i l j il ij jl.symm h.swap
    have g := pair j l i jl ij.symm il.symm h.rotate
    omega
  let e := (Fintype.equivFinOfCardEq (α:=Fin 2 × Fin (p^a)) (n:=2*p^a) (by simp)).symm
  refine le_antisymm (tau_bound _ _) (le_tau (Nat.pow_pos (prime p).pos) ?_)
  exact ⟨fun i => f (e i),fun _ _ _ ij il jl =>
    hc _ _ _ (e.injective.ne ij) (e.injective.ne il) (e.injective.ne jl)⟩

theorem critical_iff (ho : 2 < p) (ha : 2 ≤ a) :
    exactFormula (p^a) = p^(2*a+1) ↔ ∃ z, Critical p a z := by
  have hp := prime p
  have pos : 0 < a := by omega
  have hm := Nat.one_lt_pow pos.ne' hp.one_lt
  obtain ⟨h,least⟩ := all_widths _ hm
  have lo := odd_power_dvd hm hp ho (by rwa [Nat.factorization_pow_self hp]) h.1
  rw [Nat.factorization_pow_self hp] at lo
  constructor
  · intro eq
    have full := (power_full_iff hp pos).mpr
      (show (exactFormula (p^a)).factorization p ≤ 2*a+1 by rw [eq,Nat.factorization_pow_self hp])
    have ex := tau_spec (Nat.pow_pos hp.pos (n:=a)) (Nat.pow_pos hp.pos (n:=2*a+1))
    rw [full] at ex
    obtain ⟨_,cap⟩ := ex
    exact choose_critical cap
  rintro ⟨z,hz⟩
  have le := (power_full_iff hp pos).mp (double_graph pos hz)
  have pure : exactFormula (p^a) = p^(exactFormula (p^a)).factorization p := by
    rw [exactFormula,Nat.primeFactors_prime_pow pos.ne' hp,Finset.prod_singleton,
      Nat.factorization_pow_self hp]
  refine Nat.dvd_antisymm ?_ lo
  rw [pure]
  exact pow_dvd_pow p le

theorem cases125 : exactFormula 125 = 78125 ∨ exactFormula 125 = 390625 := by
  have hp : Nat.Prime 5 := by decide
  have hp3 : (125:ℕ).factorization 5 = 3 := Nat.factorization_pow_self (n:=3) hp
  have hm : 1 < 125 := by decide
  obtain ⟨h,least⟩ := all_widths 125 hm
  have lo := odd_power_dvd hm hp (by decide) (by rw [hp3];decide) h.1
  rw [hp3] at lo
  have hper : SetPeriod 125 (Torus.period (5^3)) := by
    rw [setPeriod_iff hm]
    exact ⟨period_pos _,fun n hn => periodic _ n hm hn⟩
  rw [Torus.period,Nat.primeFactors_prime_pow (by decide : 3 ≠ 0) hp, Finset.prod_singleton,
    threshold,Nat.ordCompl_self_pow hp,mul_one,Nat.clog_eq_one le_rfl hp.two_le,
    cost,Nat.factorization_pow_self hp,ite_eq_right (by decide : 5 ≠ 2)] at hper
  have e : exactFormula 125 ∣ 5^8 := least _ hper
  obtain ⟨j,hj,hf⟩ := (Nat.dvd_prime_pow hp).mp e
  rw [hf] at lo ⊢
  have low := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp lo
  rcases (show j=7 ∨ j=8 by omega) with rfl|rfl <;> decide

theorem width125_iff :
    exactFormula 125 = 390625 ↔ ¬ ∃ z, Critical 5 3 z := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have eq : exactFormula 125 = 78125 ↔ ∃ z, Critical 5 3 z :=
    critical_iff (p:=5) (a:=3) (by decide) (by decide)
  rw [← eq]
  have := cases125
  omega

#print axioms double_graph
#print axioms critical_iff
#print axioms cases125
#print axioms width125_iff
end Torus.Pencil
