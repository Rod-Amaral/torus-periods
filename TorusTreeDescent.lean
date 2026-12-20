import TorusTreeBudget

/-! Drop the first horizontal digit and the first two vertical digits. -/
namespace Torus.Tree
open Finset
variable {p a k x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}

theorem Quiet.deep (hz : Lip p z) (q : Quiet p a z)
    (hx : x < p^a) (hy : y < p^a) (h : (p:ℤ)^k ∣ (y:ℤ)-x) :
    (p:ℤ)^(k+1) ∣ z y-z x := by
  by_contra hn
  have he : Exact p k ((y:ℤ)-x) := ⟨h,fun d => hn (hz d)⟩
  have lt : k < a := by
    by_contra! hle
    have e : x = y := (Digits.mod_nat.mp ((pow_dvd_pow _ hle).trans h)).eq_of_lt_of_lt hx hy
    exact he.2 (by rw [e]; simp)
  obtain ⟨⟨d,r⟩,hr,hm⟩ := some_class he (hz h) 0
  have hd := (allowed_iff.mp hr).1
  obtain rfl : d = 0 := by omega
  change matchAt p 0 k r ((y:ℤ)-x) (z y-z x) at hm
  have nr : r ≠ 0 := by
    rintro rfl
    simp only [matchAt,ZMod.val_zero,Nat.cast_zero,mul_zero,zero_mul,add_zero,
      Int.modEq_zero_iff_dvd] at hm
    exact hn hm
  have cost : wt a 0 r ((y:ℤ)-x) (z y-z x) ≤ load a 0 r z x :=
    single_le_sum (f:=fun i : ℕ => wt a 0 r ((i:ℤ)-x) (z i-z x))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hy)
  rw [wt_exact _ _ lt he,ite_eq_left hm,q x hx r (mem_units.mpr nr)] at cost
  exact (Nat.pow_pos (prime p).pos).not_ge cost

def cut (p a : ℕ) (z : ℕ → ℤ) (x : ℕ) := z (x % p^a) / p

theorem cut_diff (hz : Lip p z) (q : Quiet p a z) (hx : x < p^a) (hy : y < p^a) :
    z y-z x = p*(cut p a z y-cut p a z x) := by
  have d := Quiet.deep hz q hx hy (k:=0) (by simp)
  rw [pow_one] at d
  have he : z x % p = z y % p := Int.modEq_iff_dvd.mpr d
  rw [cut,cut,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  linear_combination -he - Int.emod_add_mul_ediv (z y) p + Int.emod_add_mul_ediv (z x) p

theorem cut_lip (hz : Lip p z) (q : Quiet p a z) : Lip p (cut p a z) := by
  intro k x y h
  by_cases le : a ≤ k
  · have eq : x%p^a = y%p^a := Digits.mod_nat.mp ((pow_dvd_pow _ le).trans h)
    simp [cut,eq]
  have pos := Nat.pow_pos (prime p).pos (n:=a)
  have he : (p:ℤ)^k ∣ (↑(y%p^a):ℤ)-↑(x%p^a) := by
    rw [Digits.mod_nat]
    unfold Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega : k ≤ a)),
      Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega : k ≤ a))]
    exact Digits.mod_nat.mp h
  have d := Quiet.deep hz q (Nat.mod_lt x pos) (Nat.mod_lt y pos) he
  rw [cut_diff hz q (Nat.mod_lt x pos) (Nat.mod_lt y pos),pow_succ'] at d
  simpa only [cut,Nat.mod_mod] using Int.dvd_of_mul_dvd_mul_left
    (Int.natCast_ne_zero.mpr (prime p).ne_zero) d

theorem descend (ho : 2 < p) (h : Graph p (a+2) z) :
    ∃ w, Graph p (a+1) w := by
  let i : ZMod p := 0
  have b := budget h
  have q := below_active b.tight (first_active ho b) i
  have hc : Lip p (child z i) := Lip.sub h.lip i
  let w := cut p (a+1) (child z i)
  refine ⟨w,cut_lip hc q,?_⟩
  intro x hx y hy u hu xy xu yu
  rintro ⟨r,s,l,t,rx,ry,sx,sy⟩
  have inj : Function.Injective (put i) := by
    intro x y he
    simpa only [put_div] using congrArg (fun n => n / p) he
  apply h.cap _ (put_lt i hx) _ (put_lt i hy) _ (put_lt i hu) (inj.ne xy) (inj.ne xu) (inj.ne yu)
  have hor (v : ℕ) (b : ℤ)
      (e : (v:ℤ)-x ≡ b*l [ZMOD (p^(a+1):ℕ)]) :
      (put i v:ℤ)-put i x ≡ b*(p*l) [ZMOD (p^(a+2):ℕ)] := by
    rw [dx,pow_succ' p (a+1),Nat.cast_mul,mul_left_comm b]
    exact e.mul_left'
  have ver (v : ℕ) (hv : v < p^(a+1)) (b : ℤ)
      (e : (p:ℤ)*w v-p*w x ≡ b*t [ZMOD (p^(2*(a+1)):ℕ)]) :
      (p:ℤ)*z (put i v)-p*z (put i x) ≡ b*(p^2*t) [ZMOD (p^(2*(a+2)):ℕ)] := by
    rw [← mul_sub] at e
    rw [← mul_sub,dy h.lip,cut_diff hc q hx hv,
      show 2*(a+2)=2+2*(a+1) by omega,pow_add,Nat.cast_mul,Nat.cast_pow,
      ← mul_assoc (p:ℤ) p,← sq,mul_left_comm b]
    exact e.mul_left'
  exact ⟨r,s,p*l,p^2*t,hor _ _ rx,ver _ hy _ ry,hor _ _ sx,ver _ hu _ sy⟩

theorem no_graph (ho : 2 < p) (h : Graph p (a+2) z) : False := by
  induction a generalizing z with
  | zero =>
    let w : Square.Ix p → ℤ := fun i => z i.val
    apply Square.impossible (prime p) ho (z:=w)
    constructor
    · intro i j he
      rw [Square.grp_iff]
      rw [Square.col_iff] at he
      simpa only [pow_one] using h.lip (i:=1) (x:=i.val) (y:=j.val) (by rw [pow_one]; exact he)
    · intro i j k ij ik jk
      exact h.cap i i.isLt j j.isLt k k.isLt (fun e => ij (Fin.ext e))
        (fun e => ik (Fin.ext e)) (fun e => jk (Fin.ext e))
  | succ a ih =>
    obtain ⟨v,hv⟩ := descend ho h
    exact ih hv

#print axioms no_graph
end Torus.Tree
