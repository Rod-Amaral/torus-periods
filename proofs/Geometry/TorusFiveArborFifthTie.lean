import TorusFiveArborFifthLane
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Fifth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

theorem tied (L:Lip 3 W) (uk:u≠k) (E:root 3 W u=root 3 W k)
    (Q:Quiet 3 n (child W k)) (P:Quiet 3 n (child W u))
    (thin:∀s:T,s≠0 → ∃x<3^n,cross n 1 s W k x<3^n) (hx:x<3^n) (hy:y<3^n):
    W (put k x)≡W (put u y) [ZMOD (3:ℤ)^2]:=by
  have B:W (put k x)≡W (put u y) [ZMOD (3:ℤ)^1]:=by
    rw [pow_one,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3,
      residue L,residue L]
    exact E.symm
  by_contra v
  obtain ⟨s,N,M⟩:=nextMatch uk B v
  obtain ⟨a,ha,H⟩:=thin s N
  apply (not_le_of_gt H)
  rw [cross]
  apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ u))
  apply le_trans (show 3^n≤∑_∈range (3^n),1 by simp)
  apply sum_le_sum
  intro b hb
  exact (ite_eq_left ⟨uk,M _ _ _ _ ((quietPrefix (Lip.sub L k) Q).mod_put L ha hx)
    ((quietPrefix (Lip.sub L u) P).mod_put L (mem_range.mp hb) hy)⟩).ge

theorem Lane.notQuiet (D:Lane z i k r):¬Quiet 3 3 (panel z i k):=by
  intro Q
  obtain ⟨a,b,N⟩:=D.varies
  have P:0<3^2:=by decide
  have X:=quietPrefix D.good.lip Q _ (put_lt a P) _ (put_lt b P)
  apply N
  rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,
    residue D.good.lip,residue D.good.lip] at X
  exact X

theorem Lane.sameSixth (D:Lane z i k r) (G:Lane z i u r) (uk:u≠k)
    (E:base z i u≡base z i k [ZMOD (3:ℤ)^4]):
    base z i k≡base z i u [ZMOD (3:ℤ)^5]:=by
  have A:∀s:T,s≠0 → ∃x<3^3,cross 3 1 s (trim 4 z i) k x<3^3:=by
    intro s N
    by_contra! h
    apply D.notQuiet
    apply quiet_level (D.first.restrict k) D.quiet N
    intro x hx
    have B:=load_any (d:=1) D.first.free (put_lt k hx) N
    rw [load_step D.first.lip] at B
    have X:=h x hx
    norm_num at B X ⊢
    omega
  have F:=tied D.first.lip uk ((D.same _ _).mp E) D.quiet G.quiet A (by decide:0<3^3)
    (by decide:0<3^3)
  have P:0<3^3:=by decide
  rw [base,base,pt3,pt3,Int.modEq_iff_dvd,D.diff (put_lt k P) (put_lt u P),
    show (3:ℤ)^5=3^3*3^2 by decide]
  exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp F)

#print axioms Lane.sameSixth

end Fifth

end Torus.Pencil.Trio.Reach
