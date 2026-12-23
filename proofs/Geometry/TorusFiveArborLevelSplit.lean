import TorusFiveArborLevelMass
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {M₀ N₀:ℕ} {Z₀:ℕ→ℤ}

theorem prefixSilent (H:Feasible p (a+1) n z) (P:Prefix p (a+1) t z)
    (N:r≠0) (absent:∀x<p^(a+1),load (a+1) t r z x=0):
    Silent p a (t+1) z:=by
  induction t generalizing n z with
  | zero=>
    have Q:=spare H.lip (limited H.free) N (fun x hx=>by
      rw [absent x hx];exact Nat.pow_pos (prime p).pos)
    intro x hx d hd u U
    rw [show d=0 by omega]
    exact Q x hx u (mem_units.mpr U)
  | succ t ih=>
    have Q:=prefix_quiet H.lip P absent
    have B:Prefix p (a+1) t (Torus.Tree.cut p (a+1) z):=by
      intro x hx y hy
      have E:=P x hx y hy
      rw [pow_succ',cut_diff H.lip Q hx hy] at E
      exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp E
    rintro x hx (_|d) hd u U
    · exact Q x hx u (mem_units.mpr U)
    rw [shift_load H.lip Q d u hx]
    apply ih ((H.raise_height (Nat.le_succ n)).cut Q) B _ x hx d (by omega) u U
    intro y hy
    rw [←shift_load H.lip Q t r hy]
    exact absent y hy

theorem heavySplit (H:Feasible p (a+2) n z) (v:Tint p (a+2) t z f)
    (M:Majority p (a+1) (f ∘ put i) V) (C:Solid p (a+1) (f ∘ put j) W) (g:V≠W):
    Prefix p (a+1) t (child z j) ∧ Silent p a (t+1) (child z j):=by
  have e:i≠j:=by rintro rfl;exact g (M.unique C.many)
  let r:=(V-W)/(i-j)
  have N:r≠0:=div_ne_zero (sub_ne_zero.mpr g) (sub_ne_zero.mpr e)
  have P:Prefix p (a+1) t (child z j):=by
    intro x hx y hy
    have q:=(v.diff (put_lt j hx) (put_lt j hy)).mp ((C x hx).trans (C y hy).symm)
    rw [dy H.lip,pow_succ'] at q
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp q
  refine ⟨P,?_⟩
  apply prefixSilent (((H.raise_height (Nat.le_succ n)).restrict j)) P N
  apply P.gap (Lip.sub H.lip j)
  intro x hx
  have B:=v.count hx (show f (put j x)=W from C x hx) e
    (show V-W=r*(i-j) from (div_mul_cancel₀ _ (sub_ne_zero.mpr e)).symm)
  have Y:mass p (a+1) t z j x r i≤cross (a+1) t r z j x:=
    single_le_sum (f:=mass p (a+1) t z j x r) (fun _ _=>Nat.zero_le _) (mem_univ i)
  have L:=load_any (d:=t) H.free (put_lt j hx) N
  rw [load_step H.lip] at L
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  rw [mul_left_comm,←pow_succ']
  unfold Majority at M
  omega

theorem Stage.solidPay (E:Stage p M₀ N₀ Z₀ A h D s b (a+1) (n+1) z)
    (small:t+b<D) (v:Tint p (a+2) t z f) (M:Majority p (a+1) (f ∘ put i) V)
    (C:Solid p (a+1) (f ∘ put j) W) (g:V≠W):Needs p (a+1) t b z f W:=by
  obtain ⟨P,L⟩:=heavySplit E.good v M C g
  have pos:=Nat.pow_pos (prime p).pos (n:=a+1)
  refine ⟨⟨_,put_lt j pos,C _ pos⟩,?_⟩
  intro K
  exact (E.down j).reject (k:=b) (by omega) (by omega) P one_ne_zero
    (fun x hx=>L x hx t (Nat.lt_succ_self t) _ one_ne_zero)
    (fun u hu=>((K u hu).down E.good.lip j).fill C)

#print axioms heavySplit
#print axioms Stage.solidPay

end Depth

end Torus.Pencil.Arbor
