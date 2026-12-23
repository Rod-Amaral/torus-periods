import TorusFiveArborLevelNeeds
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem Frame.agree (E:Frame p A D s b (a+1) (n+1) z) (cost:b≤t) (small:t<D)
    (v:Tint p (a+2) t z f) (M:Majority p (a+1) (f ∘ put i) V)
    (C:Solid p (a+1) (f ∘ put j) W):V=W:=by
  by_cases e:i=j
  · subst j;exact M.unique C.many
  by_contra g
  let r:=(V-W)/(i-j)
  have N:r≠0:=div_ne_zero (sub_ne_zero.mpr g) (sub_ne_zero.mpr e)
  have P:Prefix p (a+1) t (child z j):=by
    intro x hx y hy
    have q:=(v.diff (put_lt j hx) (put_lt j hy)).mp ((C x hx).trans (C y hy).symm)
    rw [dy E.good.lip,pow_succ'] at q
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp q
  apply (E.down j).reject (k:=0) (by omega) (by omega) P N _ (fun x hx=>by omega)
  apply P.gap (Lip.sub E.good.lip j)
  intro x hx
  have B:=v.count hx (show f (put j x)=W from C x hx) e
    (show V-W=r*(i-j) from (div_mul_cancel₀ _ (sub_ne_zero.mpr e)).symm)
  have Y:mass p (a+1) t z j x r i≤cross (a+1) t r z j x:=
    single_le_sum (f:=mass p (a+1) t z j x r) (fun _ _=>Nat.zero_le _) (mem_univ i)
  have L:=load_any (d:=t) E.good.free (put_lt j hx) N
  rw [load_step E.good.lip] at L
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  rw [mul_left_comm,←pow_succ']
  unfold Majority at M
  omega

theorem Frame.solo (E:Frame p A D s b (a+2) (n+2) z) (small:t+1+b<D) (D5:D≤5)
    (v:Tint p (a+3) (t+1) z f) (M:Moves p (a+2) (f ∘ put i))
    (alone:Solo (Needs p (a+1) t (b+1) (child z i) (f ∘ put i)) U)
    (Y:Majority p (a+2) (f ∘ put i) V) (J:Solid p (a+2) (f ∘ put j) W):V=W:=by
  cases t with
  | zero=>
    have G:=v.down E.good.lip i
    have H:DecidedBy p (a+2) 1 1 (child z i):=fun _ _ _ _ dx=>Lip.sub E.good.lip i dx
    obtain ⟨x,y,ne,P,Q⟩:=(E.down i).dual (t:=0) (by omega) G M (G.first H)
    exact (ne ((alone _ P).trans (alone _ Q).symm)).elim
  | succ t=>exact E.agree (t:=t.succ+1) (by omega) (by omega) v Y J

#print axioms Frame.solo

end Depth

end Torus.Pencil.Arbor
