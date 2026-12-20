import TorusFiveBlock25

/-! No block of 25 entries can have constant output modulo 125. -/
namespace Torus.Five.Profile
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

theorem every125 (ht : Valid T) (x : K) (a : ℤ) :
    ∃ i k, ¬ ((T (index x i k)).val:ℤ) ≡ a [ZMOD 125] := by
  by_contra! h
  obtain ⟨z,hz,copy⟩ := realize_copy (by decide) ht
  have eq : root 5 z (x+1) = root 5 z x :=
    Classical.byContradiction fun ne => inactive ht hz copy ⟨_,_,ne⟩
  have fixed (v : ℕ) (hv : v<5^2) : z (put x v) ≡ a [ZMOD 125] := by
    let y := index x (v:K) ((v/5:ℕ):K)
    have e : y.val=put x v := by
      simp only [y,index,ZMod.val_natCast,put]
      change v<25 at hv
      omega
    rw [← e,copy]
    exact h _ _
  have sub (v w : ℕ) (hv : v<5^2) (hw : w<5^2) :
      (5:ℤ)^2 ∣ child z x w - child z x v := by
    have d := Int.modEq_iff_dvd.mp ((fixed v hv).trans (fixed w hw).symm)
    rw [dy hz.lip] at d
    norm_num at d ⊢
    omega
  have q : Quiet 5 2 (child z x) := by
    apply spare (Lip.sub hz.lip x) (sub_limit hz.lip (limited hz.free) x) (r:=1) one_ne_zero
    intro v hv
    suffices load 2 0 (1:K) (child z x) v = 0 by rw [this];decide
    apply sum_eq_zero
    intro w hw
    apply sum_eq_zero
    intro j hj
    rw [ite_eq_right]
    rintro ⟨ex,m⟩
    apply ex.2
    rw [matchAt,pow_zero,ZMod.val_one,Nat.cast_one,one_mul,one_mul,add_zero] at m
    exact m.dvd_iff.mp ((pow_dvd_pow _ (show j+1 ≤ 2 from mem_range.mp hj)).trans
      (sub v w hv (mem_range.mp hw)))
  have low : same T 0 (x+1) (z (put x 0)) := by
    intro i k
    have e := first_lock (p:=5) (a:=0) (by decide) hz q eq (by decide : 0<5^(0+2)) (put_small i k)
    rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd] at e
    obtain ⟨b,hb⟩ := e
    rw [← copy,Int.modEq_iff_dvd]
    change (25:ℤ) ∣ z (put x 0)-z (put (x+1) (put i k.val))
    rw [digit_div hz.lip,digit_div hz.lip,eq]
    exact ⟨b,by linear_combination 5*hb⟩
  have next : same T 0 (x+1) a := fun i k =>
    (low i k).trans ((fixed 0 (by decide)).of_dvd (by decide))
  exact (show x+1 ≠ x by simp) (unique125 ht (show same T 1 x a from h) next)

#print axioms every125
end Torus.Five.Profile
