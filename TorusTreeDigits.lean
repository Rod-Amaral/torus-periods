import TorusTreePlane

/-! Digit coordinates for the horizontal transversal. -/
namespace Torus.Tree
open Finset
variable {p a k x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}

theorem prime (p : ℕ) [Fact p.Prime] : p.Prime := Fact.out

def Lip (p : ℕ) (z : ℕ → ℤ) := ∀ {i x y : ℕ}, (p:ℤ)^i ∣ (y:ℤ)-x → (p:ℤ)^i ∣ z y-z x

def put (i : ZMod p) (x : ℕ) := i.val + p*x
def root (p : ℕ) (z : ℕ → ℤ) (i : ZMod p) : ZMod p := z i.val
def child (z : ℕ → ℤ) (i : ZMod p) (x : ℕ) : ℤ := z (put i x) / p

theorem put_cast (i : ZMod p) (x : ℕ) : (put i x : ZMod p) = i := by
  simp [put]

omit [Fact p.Prime] in
theorem put_zero (i : ZMod p) : put i 0 = i.val := by simp [put]

theorem put_div (i : ZMod p) (x : ℕ) : put i x / p = x := by
  rw [put,Nat.add_mul_div_left _ _ (prime p).pos,Nat.div_eq_of_lt (ZMod.val_lt i),zero_add]

theorem put_self (p : ℕ) [Fact p.Prime] (x : ℕ) : put (x : ZMod p) (x/p) = x := by
  rw [put,ZMod.val_natCast,Nat.mod_add_div]

theorem put_lt (i : ZMod p) (hx : x < p^a) : put i x < p^(a+1) := by
  have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hx)
  rw [Nat.mul_succ] at this
  have := ZMod.val_lt i
  rw [put,pow_succ']
  omega

theorem sum_digits (p a : ℕ) [Fact p.Prime] (f : ℕ → ℕ) :
    (∑ x ∈ range (p^(a+1)), f x) = ∑ i : ZMod p, ∑ x ∈ range (p^a), f (put i x) := by
  symm
  rw [← sum_product']
  apply sum_bij (fun u _ => put u.1 u.2)
  · intro u hu
    exact mem_range.mpr (put_lt _ (mem_range.mp (mem_product.mp hu).2))
  · intro u _ v _ h
    apply Prod.ext
    · simpa only [put_cast] using congrArg (fun n : ℕ => (n : ZMod p)) h
    · simpa only [put_div] using congrArg (fun n : ℕ => n / p) h
  · intro x hx
    refine ⟨((x : ZMod p),x/p),mem_product.mpr ⟨mem_univ _,mem_range.mpr ?_⟩,put_self p x⟩
    rw [Nat.div_lt_iff_lt_mul (prime p).pos, ← pow_succ]
    exact mem_range.mp hx
  · intros; rfl

theorem dx (i : ZMod p) (x y : ℕ) :
    (put i y:ℤ)-put i x = p*((y:ℤ)-x) := by simp [put,mul_sub]

theorem dy (hz : Lip p z) (i : ZMod p) (x y : ℕ) :
    z (put i y) - z (put i x) = p * (child z i y - child z i x) := by
  have d : (p:ℤ) ∣ z (put i y)-z (put i x) := by
    simpa using hz (i:=1) (x:=put i x) (y:=put i y) (by rw [dx,pow_one]; exact dvd_mul_right _ _)
  have he : z (put i x) % p = z (put i y) % p := Int.modEq_iff_dvd.mpr d
  unfold child
  linear_combination -he - Int.emod_add_mul_ediv (z (put i y)) p + Int.emod_add_mul_ediv (z (put i x)) p

theorem Lip.sub (hz : Lip p z) (i : ZMod p) : Lip p (child z i) := by
  intro k x y h
  have e := hz (i:=k+1) (x:=put i x) (y:=put i y)
    (by rw [dx,pow_succ']; exact mul_dvd_mul_left _ h)
  rw [dy hz,pow_succ'] at e
  exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr (prime p).ne_zero) e

theorem residue (hz : Lip p z) (i : ZMod p) (x : ℕ) :
    (z (put i x) : ZMod p) = root p z i := by
  rw [root,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd,← put_zero i,dy hz]
  exact dvd_mul_right _ _

theorem digit_div (hz : Lip p z) (i : ZMod p) (x : ℕ) :
    z (put i x) = (root p z i).val + (p:ℤ)*child z i x := by
  have eq := residue hz i x
  have mod : (z (put i x) % p) = (root p z i).val := by
    have e : z (put i x) ≡ ((root p z i).val:ℤ) [ZMOD p] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact eq
    exact (show _ = _ from e).trans (Int.emod_eq_of_lt (Nat.cast_nonneg _)
      (Int.ofNat_lt.mpr (ZMod.val_lt _)))
  rw [← mod,child,Int.emod_add_mul_ediv]

end Torus.Tree
