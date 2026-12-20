import TorusPencilSecond
import TorusTreeSelect
import TorusTransfer

/-! The least period at a prime power as the first height for a compatible graph. -/
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a b : ℕ} [Fact p.Prime] {z : ℕ → ℤ}

structure Feasible (p a b : ℕ) (z : ℕ → ℤ) : Prop where
  lip : Lip p z
  free : Free p a (p^b) z

def heightIndex (p a : ℕ) := (exactFormula (p^a)).factorization p

theorem choose_feasible {f : Fin (2*p^a) → Point}
    (cap : Cap (p^a) (p^b) f) : ∃ z, Feasible p a b z := by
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

open Torus.Transfer Digits

theorem double_feasible (ha : 0 < a) (ab : a ≤ b) (hz : Feasible p a b z) :
    tau (p^a) (p^b) = 2*p^a := by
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
      ab ha (i.isLt.trans_le ht) (l.isLt.trans_le ht)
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

theorem feasible_iff (ha : 0 < a) (ab : a ≤ b) :
    (∃ z, Feasible p a b z) ↔ heightIndex p a ≤ b := by
  rw [heightIndex, ← power_full_iff (prime p) ha]
  refine ⟨fun ⟨_,hz⟩ => double_feasible ha ab hz,fun eq => ?_⟩
  have hc := tau_spec (Nat.pow_pos (prime p).pos (n:=a)) (Nat.pow_pos (prime p).pos (n:=b))
  rw [eq] at hc
  obtain ⟨_,cap⟩ := hc
  exact choose_feasible cap

#print axioms feasible_iff
end Torus.Pencil
