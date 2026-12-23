import TorusFiveUnitaryFactor

/-! Splitting a width into congruence classes needs no coprimality. -/
namespace Torus
variable {r s u k m n p a b c : ℕ}

theorem divide_line_width {A B C : Point}
    (bx : B.1 ≡ A.1 [ZMOD u]) (cx : C.1 ≡ A.1 [ZMOD u])
    (hl : Line r s (A.1/u,A.2) (B.1/u,B.2) (C.1/u,C.2)) :
    Line (r*u) s A B C := by
  obtain ⟨i,j,x,y,hx,hy,hz,hw⟩ := hl
  have lift {v w : ℤ} (h : v ≡ w [ZMOD u]) : v-w = u*(v/u-w/u) := by
    have d := Int.emod_add_mul_ediv v u
    rw [show v % u = w % u from h] at d
    linear_combination Int.emod_add_mul_ediv w u - d
  rw [mul_comm r u]
  refine ⟨i,j,u*x,y,?_,hy,?_,hw⟩
  · rw [lift bx,mul_left_comm i,Nat.cast_mul]
    exact hx.mul_left'
  rw [lift cx,mul_left_comm j,Nat.cast_mul]
  exact hz.mul_left'

theorem tau_mul_upper (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) :
    tau (r*u) s ≤ u * tau r s := by
  classical
  let k := tau (r*u) s
  obtain ⟨f, hf⟩ := tau_spec (Nat.mul_pos hr hu) hs
  let _ : NeZero u := ⟨hu.ne'⟩
  let row : Fin k → ZMod u := fun i => (f i).1
  let fiber (a : ZMod u) := {i : Fin k // row i = a}
  have bound (a : ZMod u) : Fintype.card (fiber a) ≤ tau r s := by
    let e := (Fintype.equivFin (fiber a)).symm
    let g (i : Fin (Fintype.card (fiber a))) := (e i).val
    have inj : Function.Injective g := fun _ _ he => e.injective (Subtype.ext he)
    have same (i j) : (f (g i)).1 ≡ (f (g j)).1 [ZMOD u] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp ((e i).property.trans (e j).property.symm)
    apply le_tau hr
    refine ⟨fun i => ((f (g i)).1/u,(f (g i)).2),?_⟩
    intro i j l hij hil hjl hl
    exact hf _ _ _ (inj.ne hij) (inj.ne hil) (inj.ne hjl)
      (divide_line_width (A:=f (g i)) (B:=f (g j)) (C:=f (g l)) (same j i) (same l i) hl)
  let idx (a : ZMod u) : fiber a ↪ Fin (tau r s) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using bound a))
  let enc : (Σ a, fiber a) ↪ (Σ _ : ZMod u, Fin (tau r s)) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl _) idx
  let e := (Equiv.sigmaFiberEquiv row).symm.toEmbedding.trans
    (enc.trans (Equiv.sigmaEquivProd _ _).toEmbedding)
  simpa [k] using Fintype.card_le_of_embedding e

theorem full_dvd_width (hr : 0 < r) (hn : 0 < n) (hu : 0 < u)
    (h : tau (r*u) n = 2*(r*u)) : tau r n = 2*r := by
  have e := tau_mul_upper hr hn hu
  rw [h,mul_comm r u,mul_left_comm 2] at e
  exact le_antisymm (tau_bound _ _) (Nat.le_of_mul_le_mul_left e hu)

theorem Amplifies.restrict_power (hp : p.Prime) (hr : 0 < r) (co : r.Coprime p)
    (h : Amplifies r p (a+c) b) : Amplifies r p a b := by
  intro s hs
  have pos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hs).1 (period_pos r)
  apply le_antisymm (amplify_bound hp hr pos (divisor_coprime hp co hs) a b)
  have he := h s hs
  rw [pow_add,← mul_assoc,mul_comm (p^a),mul_assoc (p^c)] at he
  have u := tau_mul_upper (Nat.mul_pos hr (Nat.pow_pos hp.pos (n:=a)))
    (Nat.mul_pos pos (Nat.pow_pos hp.pos (n:=b))) (Nat.pow_pos hp.pos (n:=c))
  rw [he] at u
  exact Nat.le_of_mul_le_mul_left u (Nat.pow_pos hp.pos)

theorem exponent_mono_power (hp : p.Prime) (hr : 0 < r) (co : r.Coprime p)
    (ha : 0 < a) (le : a ≤ c) :
    (exactFormula (r*p^a)).factorization p ≤ (exactFormula (r*p^c)).factorization p := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  have big (j) (hj : 0 < j) : 1 < r*p^j :=
    (Nat.one_lt_pow hj.ne' hp.one_lt).trans_le (Nat.le_mul_of_pos_left _ hr)
  obtain ⟨per,least⟩ := formula_period _ (big _ ha)
  have large := big (a+t) (by omega)
  apply (amplification_iff hp hr ha co (big _ ha) per.1 least).mp
  apply Amplifies.restrict_power (c:=t) hp hr co
  exact amplifies_of_period hp hr (by omega) co large (formula_period _ large).1.1 le_rfl

#print axioms tau_mul_upper
#print axioms full_dvd_width
#print axioms exponent_mono_power
end Torus
