import TorusFiveInterleaveRead
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n : ℕ} {e g v : ℕ} {w : ℕ}

def lockstep (t x y z r s:ℕ) : Prop :=
  r=s → ∀ k:ℕ, k≤t → (2:ℤ)^k ∣ (y:ℤ)-x → k<t ∧ (2:ℤ)^k ∣ (z:ℤ)-x

def pack (e x:ℕ) := e+2*x

theorem starts (he:e<2) : pack e x%2=e := by unfold pack;omega

theorem pack_diff (e x y k:ℕ) :
    (2:ℤ)^(k+1) ∣ (↑(pack e y):ℤ)-pack e x ↔ (2:ℤ)^k ∣ (y:ℤ)-x := by
  simp only [pack,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_sub_add_left_eq_sub,
    ←mul_sub,pow_succ',Int.mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)]

theorem unpack (u:lockstep (t+1) x y z r s) (h:x%2=y%2) (g:x%2=z%2) :
    lockstep t (x/2) (y/2) (z/2) r s := by
  intro rs k bound dx
  obtain ⟨l,d⟩ := u rs (k+1) (by omega) (merge h dx)
  rw [diff_digit (p:=2) g.symm,pow_succ',Nat.cast_ofNat,
    Int.mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)] at d
  exact ⟨by omega,d⟩

theorem same_section (ha:0<a) (hx:x<2^a) (hy:y<2^a) (hz:z<2^a)
    (fx:x≠y) (fz:x≠z) (yz:y≠z) : ¬joined a t e x y r e z r := by
  intro h
  apply same (p:=2) (a:=a) (D:=1) (i:=0) Nat.prime_two ha hx hy hz fx fz yz
  unfold joined at h
  rw [show 2*a-1=1+cost 2 a by simp [cost];omega,←one_mul ((2:ℤ)^a),
    ←one_mul ((2:ℤ)^(1+cost 2 a))] at h
  apply shrink one_ne_zero one_ne_zero h <;> simp [mark,weave,tagged] <;> ring

theorem make_lock (ha:0<a) (large:p≤2^t) (he:e<2) (hg:g<2) (hv:v<2)
    (hx:x<2^a) (hy:y<2^a) (hz:z<2^a) (hr:r<p) (hw:w<p)
    (different:e=g → x=y → r≠s) (last:e=v → x=z → r≠w) (other:g=v → y=z → s≠w)
    (H:Flat ((2:ℤ)^a) ((2:ℤ)^(2*a-1)) (mark a t e x r) (mark a t g y s) (mark a t v z w)) :
    lockstep (t+1) (pack e x) (pack g y) (pack v z) r s := by
  intro eq k le h
  subst s
  cases k with
  | zero => simp
  | succ k =>
    have u : pack e x%2=pack g y%2 := (mod_nat (p:=2) (k:=1) |>.mp
      ((pow_dvd_pow _ (by omega : 1≤k+1)).trans h))
    rw [starts he,starts hg] at u
    subst g
    have st : ¬ (2:ℤ)^a ∣ (y:ℤ)-x :=
      fun d => different rfl ((mod_nat.mp d).eq_of_lt_of_lt hx hy) rfl
    have J : joined a t e x y r v z w := H
    obtain rfl := same_bit J ha he hv st
    rw [pack_diff] at h ⊢
    have lo := recover J k (by omega) h st
    refine ⟨?_,lo⟩
    by_contra! no
    have eqk : k=t := by omega
    subst k
    obtain rfl := restore_r J (hr.trans_le large) (hw.trans_le large) h st
    have fx : x≠y := fun e => different rfl e rfl
    have fz : x≠z := fun e => last rfl e rfl
    have yz : y≠z := fun e => other rfl e rfl
    exact same_section ha hx hy hz fx fz yz H

#print axioms make_lock
end Torus.Interleave
