import TorusFiveInterleavePeriod
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}

theorem extend_two (hx:x<2^a) (le:a≤n) : encode 2 n x=encode 2 a x := by
  induction a generalizing n x with
  | zero =>
    have ex : x=0 := by simp at hx;omega
    subst x
    induction n with
    | zero => rfl
    | succ n ih =>
      conv_lhs => rw [encode,Nat.zero_div,ih (Nat.zero_le n)]
      simp [encode,digit]
  | succ a ih =>
    cases n with
    | zero => omega
    | succ n =>
      have lt : x/2<2^a := by rwa [Nat.div_lt_iff_lt_mul (by decide),←pow_succ]
      rw [encode,encode,ih lt (by omega : a≤n)]

theorem unpack_bits (hx:x<2^a) (hy:y<2^a) (hr:r<2^t) (hs:s<2^t)
    (u:(2:ℤ)^d ∣ weave a t y s-weave a t x r) :
    (2:ℤ)^((d+1)/2)∣(y:ℤ)-x ∧ (2:ℤ)^(d/2)∣(s:ℤ)-r := by
  let m:=a+t+d+1
  have ha : a≤m := by unfold m;omega
  have ht : t≤m := by unfold m;omega
  have e : (2:ℤ)^d∣weave m m y s-weave m m x r := by
    rwa [weave,weave,extend_two hy ha,extend_two hs ht,extend_two hx ha,extend_two hr ht]
  have sub (j:ℕ) (l:j≤d) : (2:ℤ)^j∣weave m m y s-weave m m x r :=
    (pow_dvd_pow _ l).trans e
  have hi : d/2 ≤ m := by unfold m;omega
  have g := read_both hi hi (sub _ (by omega))
  refine ⟨?_,g.2⟩
  rcases Nat.even_or_odd' d with ⟨k,same|same⟩
  · rw [show (d+1)/2=d/2 by omega];exact g.1
  rw [show (d+1)/2=k+1 by omega]
  exact read_x (by unfold m;omega : k<m) (by unfold m;omega : k≤m) (sub _ (by omega))

theorem weave_deep (a t:ℕ) (dx:(2:ℤ)^((d+1)/2)∣(y:ℤ)-x)
    (dr:(2:ℤ)^(d/2)∣(s:ℤ)-r) :
    (2:ℤ)^d∣weave a t y s-weave a t x r := by
  rw [weave,weave,add_sub_add_comm,←mul_sub]
  apply dvd_add
  · exact (pow_dvd_pow _ (by simp only [stride,↓reduceIte];omega)).trans (shared dx)
  have f := mul_dvd_mul_left (2:ℤ) (shared (a:=t) dr)
  norm_num only [Nat.cast_ofNat] at f
  rw [←pow_succ'] at f
  exact (pow_dvd_pow _ (by simp only [stride,↓reduceIte];omega)).trans f

#print axioms unpack_bits
#print axioms weave_deep
end Torus.Interleave
