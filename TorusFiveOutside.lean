import TorusFiveCore

/-! Any occupied slope at a different pair of input digits is unavailable within a row. -/
namespace Torus.Five
open Torus.Pencil Torus.Tree
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {x y : I} {d : ℕ}

def Outside (T : Data) (x : I) (d : ℕ) (s : K) :=
  ∃ (y t : I), ¬ (25:ℤ) ∣ (y.val:ℤ)-x.val ∧ (t.val:K) = s ∧
    fits 5 3 d t.val ((y.val:ℤ)-x.val) (((T y).val:ℤ)-(T x).val)

theorem lift_ratio {u v : ℤ} {s : K} (hu : (u:K) ≠ 0) (he : (v:K) = s*u) :
    ∃ t : I, (t.val:K) = s ∧ v ≡ (t.val:ℤ)*u [ZMOD (5:ℤ)^3] := by
  have nd : ¬ (5:ℤ) ∣ u := fun h => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mpr h)
  obtain ⟨b,hb⟩ := inverse (p:=5) nd 3
  let t : I := ⟨((v*b:ℤ):ZMod (5^3)).val,ZMod.val_lt _⟩
  have hm : v*b ≡ (t.val:ℤ) [ZMOD (5:ℤ)^3] := by
    change v*b ≡ (t.val:ℤ) [ZMOD ((5^3:ℕ):ℤ)]
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
    exact (ZMod.natCast_zmod_val _).symm
  have e : v ≡ (t.val:ℤ)*u [ZMOD (5:ℤ)^3] := by
    apply Int.ModEq.trans _ (hm.mul_right _)
    simpa only [Nat.cast_ofNat,one_mul,mul_one,mul_comm,mul_left_comm,mul_assoc] using hb.symm.mul_right v
  have low := e.of_dvd (show ((5:ℕ):ℤ) ∣ (5:ℤ)^3 by decide)
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast] at low
  exact ⟨t,mul_right_cancel₀ hu (low.symm.trans he),e⟩

theorem cover {u v : ℤ} {s : K} {j : ℕ}
    (outside : ¬ (25:ℤ) ∣ (y.val:ℤ)-x.val)
    (dx : (y.val:ℤ)-x.val = 5^j*u)
    (dy : ((T y).val:ℤ)-(T x).val = 5^(d+j)*v)
    (hu : (u:K) ≠ 0) (he : (v:K) = s*u) : Outside T x d s := by
  obtain ⟨t,ht,eq⟩ := lift_ratio hu he
  refine ⟨y,t,outside,ht,?_⟩
  rw [fits,dx,dy]
  norm_num only [Nat.cast_ofNat]
  rw [pow_add _ d j,add_comm 3 d,pow_add _ d 3,
    show (5:ℤ)^d*t.val*(5^j*u) = 5^d*((t.val*u)*5^j) by ring,mul_assoc,mul_comm ((5:ℤ)^j) v]
  exact (eq.mul_right _).mul_left'

theorem lock (ht : Valid T) (small : d ≤ 3) (all : ∀ s, s ≠ 0 → Outside T x d s)
    {u v : ℤ} (dx : (y.val:ℤ)-x.val = 25*u)
    (dy : ((T y).val:ℤ)-(T x).val = 5^(d+2)*v) : (v:K) = 0 := by
  by_cases xy : x = y
  · subst y
    rw [sub_self] at dy
    rw [(mul_eq_zero.mp dy.symm).resolve_left (by positivity),Int.cast_zero]
  have hu : (u:K) ≠ 0 := by
    intro e
    obtain ⟨q,hq⟩ := five_dvd _ e
    apply xy
    apply Fin.ext
    have := x.isLt
    have := y.isLt
    omega
  by_contra hv
  obtain ⟨z,t,hz,he,hf⟩ := all _ (div_ne_zero hv hu)
  have xz : x ≠ z := by rintro rfl;exact hz (by simp)
  have yz : y ≠ z := by rintro rfl;exact hz ⟨u,dx⟩
  have ht' : ¬ 5 ∣ t.val := fun h => div_ne_zero hv hu
    (he.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have em : v ≡ (t.val:ℤ)*u [ZMOD ((5:ℕ):ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,he,div_mul_cancel₀ _ hu]
  apply ht.2 x y z xy xz yz ⟨d,Nat.lt_succ_iff.mpr small⟩ t (Or.inl ht') _ hf
  change fits 5 3 d t.val _ _
  rw [fits,dx,dy]
  norm_num only [Nat.cast_ofNat]
  rw [show 3+d = d+2+1 by omega,pow_succ _ (d+2),
    show (5:ℤ)^d*t.val*(25*u) = 5^(d+2)*((t.val:ℤ)*u) by ring]
  exact Int.ModEq.mul_left' em

#print axioms lock
end Torus.Five
