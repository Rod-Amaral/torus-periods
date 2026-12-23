import TorusFiveArborLevelVote
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {M₀ N₀:ℕ} {Z₀:ℕ→ℤ}

theorem Stage.prefix (odd:2<p) (reg:Orderly p M₀ N₀ Z₀) (E:Stage p M₀ N₀ Z₀ A h D s 0 (A+D) n z)
    (live:¬Quiet p (A+D+1) z) (small:t≤D):Prefix p (A+D+1) t z:=by
  induction t with
  | zero=>intro x hx y hy;rw [pow_zero];exact one_dvd _
  | succ t ih=>
    have H:=ih (by omega)
    have J:A+D=(A+D-(t+1))+t+1:=by omega
    let a:=A+D-(t+1)
    have L:Stage p M₀ N₀ Z₀ A h D s 0 (a+t+1) n z:=by
      rw [show a+t+1=A+D from J.symm];exact E
    rw [J] at H live ⊢
    exact L.extend odd reg live small H

theorem Stage.awake (E:Stage p M₀ N₀ Z₀ A h (D+1) s 0 (A+(D+1)) (h+2*(D+1)) z):
    ¬Quiet p (A+(D+1)+1) z:=by
  intro Q
  have B:=E.node
  rw [show h+2*(D+1)=h+2*D+1+1 by omega] at B
  exact E.past D (by omega) ⟨_,(B.lower Q).branch 0,
    (E.low.shift E.good.lip Q).branch (E.good.cut Q).lip 0⟩

theorem orderedImpossible (top:Feasible p M₀ N₀ Z₀) (reg:Orderly p M₀ N₀ Z₀)
    (odd:2<p) (N:s≠0) (pos:0<A) (cap:h≤heightIndex p (A+1)):
    ¬Occurs p M₀ N₀ Z₀ A h D s:=by
  induction D using Nat.strong_induction_on with
  | ind D ih=>
    rintro ⟨z,u,L⟩
    have H:=u.valid top
    have E:Stage p M₀ N₀ Z₀ A h D s 0 (A+D) (h+2*D) z:=
      ⟨top,u,L,rfl,rfl,ih⟩
    have P:Prefix p (A+D+1) D z:=by
      cases D with
      | zero=>intro x hx y hy;rw [pow_zero];exact one_dvd _
      | succ D=>exact E.prefix odd reg E.awake (le_refl _)
    have K:=index_steps p (a:=A+1) (by omega) D
    rw [show A+1+D=A+D+1 by omega] at K
    obtain ⟨x,hx,W⟩:=H.half (by omega:0<A+D) P (by omega) N
    exact (not_lt_of_ge W) (L x hx)

#print axioms orderedImpossible

end Depth

end Torus.Pencil.Arbor
