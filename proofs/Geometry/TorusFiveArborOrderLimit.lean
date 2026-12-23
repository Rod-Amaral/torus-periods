import TorusFiveArborOrderRoute
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

open Peaks Torus.Chain

theorem shortPrefix (H:Feasible p (a+1) (a+1+(d+1)) z)
    (S:Short p (a+1) (d+1) z) (P:Prefix p (a+1) d z):a=0:=by
  have B:¬Prefix p (a+1) (d+1) z:=fun C=>(initial C).long (by omega) S
  have Q (i:F) (x:ℕ) (X:x<p^a):2*cross a d (0:F) z i x<p^a:=by
    have T:=(short_iff z).mp S _ (put_lt i X)
    rw [load_step H.lip] at T
    have:=Nat.pow_pos (prime p).pos (n:=a)
    omega
  have det:=first_if_children H.lip (fun i=>(P.thin_step H.lip Q i).2)
  cases a with
  | zero=>rfl
  | succ a=>
    have U:Pocket p (d+1) 1 (a+1) z:=earlyPocket H P B (by omega:0≤d) det
    obtain ⟨m,w,T⟩:=Peaks.reduce (.inr (by omega)) H U
    obtain ⟨u,hu,R⟩:=T.data
    have G:Short p (a+1) 0 w:=Short.inside (a:=a+1) (k:=1) (b:=d+1)
      (by simpa only [add_zero] using S) hu R
    have K:Prefix p (a+1) 0 w:=by intro x hx y hy;rw [pow_zero];exact one_dvd _
    exact False.elim ((initial K).long (by omega) G)

theorem lateWidth (H:Feasible p (a+1) (a+1+L) z) (P:Prefix p (a+1) L z):a≤1:=by
  cases a with
  | zero=>omega
  | succ a=>
    have A:=H.index_le (by omega)
    have B:=index_high p (by omega:1<a+1+1)
    obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show L≠0 by omega)
    rw [show a+1+1+(d+1)=a+1+(d+1)+1 by omega] at H
    exact Nat.succ_le_succ (Nat.le_of_eq (shortPrefix (H.restrict 0)
      (interior H P (by omega) 0) (P.down H.lip 0)))

#print axioms shortPrefix
#print axioms lateWidth

end Orders

end Depth

end Torus.Pencil.Arbor
