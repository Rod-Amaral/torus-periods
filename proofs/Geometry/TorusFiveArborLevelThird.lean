import TorusFiveArborLevelThirdVote
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {M₀ N₀:ℕ} {Z₀:ℕ→ℤ}

theorem Stage.threePrefix (three:p=3) (N:s≠0) (short:D≤A+5) (E:Stage p M₀ N₀ Z₀ A h D s 0 (A+D) n z)
    (tight:n≤2*(A+D+1)+3) (small:t≤D):Prefix p (A+D+1) t z:=by
  induction t with
  | zero=>intro x hx y hy;rw [pow_zero];exact one_dvd _
  | succ t ih=>
    have H:=ih (by omega)
    have J:A+D=(A+D-(t+1))+t+1:=by omega
    let a:=A+D-(t+1)
    have L:Stage p M₀ N₀ Z₀ A h D s 0 (a+t+1) n z:=by
      rw [show a+t+1=A+D from J.symm];exact E
    rw [J] at H tight ⊢
    exact L.thirdMore three N (by omega) (by omega) tight small H

theorem threeImpossible (top:Feasible p M₀ N₀ Z₀) (small:h≤2*(A+1)+3)
    (three:p=3) (N:s≠0) (short:D≤A+5) (pos:0<A) (cap:h≤heightIndex p (A+1)):
    ¬Occurs p M₀ N₀ Z₀ A h D s:=by
  induction D using Nat.strong_induction_on with
  | ind D ih=>
    rintro ⟨z,u,L⟩
    have H:=u.valid top
    have E:Stage p M₀ N₀ Z₀ A h D s 0 (A+D) (h+2*D) z:=
      ⟨top,u,L,rfl,rfl,fun _ e=>ih _ e (by omega)⟩
    have P:=E.threePrefix three N short (by omega) (le_refl D)
    have K:=index_steps p (a:=A+1) (by omega) D
    rw [show A+1+D=A+D+1 by omega] at K
    obtain ⟨x,hx,W⟩:=H.half (by omega:0<A+D) P (by omega) N
    exact (not_lt_of_ge W) (L x hx)

#print axioms threeImpossible

/-- At three, the height exponent 2m+3 is covered if 2D≤m+4. -/
theorem halfThree (three:p=3) (N:s≠0) (length:2*D≤B+1+4) (room:D<B) (H:Feasible p (B+1) n z)
    (low:n≤2*(B+1)+3) (tight:n≤heightIndex p (B+1-D)+2*D):
    ∃x<p^(B+1),p^B≤2*load (B+1) D s z x:=by
  have odd:2<p:=by omega
  by_contra! L
  have K:=(odd_index (show 1<B+1 by omega) odd).trans (H.index_le (by omega))
  obtain ⟨h,rfl⟩:=Nat.exists_eq_add_of_le' (show 2*D≤n by omega)
  apply threeImpossible (D:=D) (h:=h) H (by omega) three N (by omega) (show 0<B-D by omega)
  · rw [show B-D+1=B+1-D by omega];omega
  refine ⟨z,?_,?_⟩
  · rw [show B-D+D=B by omega]
    exact .start
  rw [show B-D+D=B by omega]
  exact L

#print axioms halfThree

end Depth

end Torus.Pencil.Arbor
