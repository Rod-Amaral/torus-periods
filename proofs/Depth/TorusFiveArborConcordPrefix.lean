import TorusFiveArborConcordTower
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p

theorem match_one (L:Lip p z) (E:root p z l=root p z i) : Match p m 1 z i l:=by
  intro x _ y _
  rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,residue L,residue L,E]

theorem repeated (odd:2<p) (H:Feasible p (a+2) (n+2) z)
    (act:Active (root p z)) (li:l≠i) (E:root p z l=root p z i)
    (small:b≤a+1) (tight:∀t<b,n≤heightIndex p (a-t+1)+2*t):
    Match p (a+1) (b+1) z i l:=
  (match_one H.lip E).tower odd H li small tight
    (no_second H.lip H.free act i) (no_second H.lip H.free act l)

theorem Match.internal (M:Match p m (b+1) z i l) (L:Lip p z) :Prefix p m b (child z i):=by
  intro x X y Y
  have P:=Nat.pow_pos (prime p).pos (n:=m)
  have :=dvd_sub (M _ X 0 P) (M _ Y 0 P)
  rw [sub_sub_sub_cancel_left,dy L,pow_succ'] at this
  exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp this

theorem Match.nextGraph_prefix (M:Match p m (b+2) z i l) (L:Lip p z)
    (W:Quiet p m (child z i)) :Prefix p m b (nextGraph p m z i):=by
  intro x X y Y
  have E:=M.internal L x X y Y
  rw [cut_diff (Lip.sub L i) W X Y,pow_succ'] at E
  exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp E

theorem equal_prefix (odd:2<p) {c:ℕ} (H:Feasible p (a+2) (2*(a+2)+c) z)
    (M:Active (root p z)) (li:l≠i) (E:root p z l=root p z i)
    (small:b≤a+1) (bound:∀t:ℕ,a+2-b≤t → t≤a+1 → 2*t+c≤heightIndex p t):
    Match p (a+1) (b+1) z i l:=by
  rw [show 2*(a+2)+c=2*(a+1)+c+2 by omega] at H
  apply repeated odd H M li E small
  intro t ht
  have :=bound (a-t+1) (by omega) (by omega)
  omega
end Torus.Pencil.Arbor.Depth
