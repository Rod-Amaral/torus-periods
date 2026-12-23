import TorusFiveArborLevelDryBound
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem early (lip:Lip p z) (P:Prefix p (a+1) t z) (ct:c≤t)
    (absent:∀x<p^(a+1),load (a+1) t r z x=0):
    ∀x<p^(a+1),∀d<c,∀u:F,u≠0 → load (a+1) d u z x=0:=by
  induction t generalizing z c with
  | zero=>intro x hx d hd;omega
  | succ t ih=>
    have Q:=prefix_quiet lip P absent
    have B:Prefix p (a+1) t (Torus.Tree.cut p (a+1) z):=by
      intro x hx y hy
      have E:=P x hx y hy
      rw [pow_succ',cut_diff lip Q hx hy] at E
      exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp E
    rintro x hx (_|d) hd u U
    · exact Q x hx u (mem_units.mpr U)
    rw [shift_load lip Q d u hx]
    apply ih (c:=t) (cut_lip lip Q) B le_rfl _ x hx d (by omega) u U
    intro y hy
    rw [←shift_load lip Q t r hy]
    exact absent y hy

omit [Fact p.Prime] in
theorem tintPre (v:Tint p a t z f):Prefix p a t z:=by
  intro x hx y hy
  rw [((v x hx y hy).of_dvd (pow_dvd_pow _ (Nat.le_succ t))).dvd_iff]
  exact dvd_mul_right _ _

theorem budgetAgree (odd:2<p) (H:Feasible p (a+2) (a+2+(b+1)) z) (ha:0<a)
    (ct:c≤t) (bad:¬Dry p (a+1) b c z) (v:Tint p (a+2) t z f)
    (M:Majority p (a+1) (f ∘ put i) V) (C:Solid p (a+1) (f ∘ put j) W):V=W:=by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [show a.succ+2+(b+1)=a.succ+1+(b+1)+1 by omega] at H
  by_cases e:i=j
  · subst j;exact M.unique C.many
  by_contra g
  let r:=(V-W)/(i-j)
  have N:r≠0:=div_ne_zero (sub_ne_zero.mpr g) (sub_ne_zero.mpr e)
  have P:Prefix p (a.succ+1) t (child z j):=by
    intro x hx y hy
    have q:=(v.diff (put_lt j hx) (put_lt j hy)).mp ((C x hx).trans (C y hy).symm)
    rw [dy H.lip,pow_succ'] at q
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp q
  have U:=H.restrict j
  apply bad (Dry.keep H ((show Prefix p (a.succ+2) t z from tintPre v).lower ct)
    (allDry odd U ?_) )
  apply early (r:=r) U.lip P ct
  apply P.gap (Lip.sub H.lip j)
  intro x hx
  have B:=v.count hx (show f (put j x)=W from C x hx) e
    (show V-W=r*(i-j) from (div_mul_cancel₀ _ (sub_ne_zero.mpr e)).symm)
  have Y:mass p (a.succ+1) t z j x r i≤cross (a.succ+1) t r z j x:=
    single_le_sum (f:=mass p (a.succ+1) t z j x r) (fun _ _=>Nat.zero_le _) (mem_univ i)
  have L:=load_any (d:=t) H.free (put_lt j hx) N
  rw [load_step H.lip] at L
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  rw [mul_left_comm,←pow_succ']
  unfold Majority at M
  norm_num [Nat.succ_eq_add_one,Nat.add_assoc] at M B Y L ⊢
  omega

#print axioms budgetAgree

end Depth

end Torus.Pencil.Arbor
