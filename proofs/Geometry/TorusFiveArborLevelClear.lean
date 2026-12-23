import TorusFiveArborLevelFilled
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

def Clear (p a D k:ℕ) (z:ℕ→ℤ) (u:ℕ):Prop:=
  ∀y<p^(a+1),∀b<k,Exact p b ((y:ℤ)-u) → ¬Exact p (b+D) (z y-z u)

theorem Clear.up (H:Feasible p (a+2) n z) (G:Filled p a D k (child z i) u)
    (Q:Clear p a D k (child z i) u):Clear p (a+1) D (k+1) z (put i u):=by
  intro y hy b hb E L
  obtain ⟨l,y,hY,rfl⟩:=breakdown hy
  cases b with
  | zero=>
    rw [zero_add] at L
    have li:l≠i:=by
      rintro rfl
      apply E.2
      rw [dx,pow_one]
      exact dvd_mul_right _ _
    exact L.2 (G.extra H li hY L.1)
  | succ b=>
    have Eq:(p:ℤ)∣(put l y:ℤ)-put i u:=
      (dvd_pow_self _ (Nat.succ_ne_zero b)).trans E.1
    rw [← Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff] at Eq
    simp only [Int.cast_natCast,put_cast] at Eq
    subst l
    rw [dx] at E
    rw [dy H.lip,show b.succ+D=b+D+1 by omega] at L
    exact Q _ hY b (by omega) (exact_shrink E) (exact_shrink L)

theorem Pocket.protectedClass (odd:2<p) (S:Pocket p D k a z) (H:Feasible p (a+1) n z)
    (small:k<a) (tight:n≤heightIndex p (a-k+1)+(D+k)):
    ∃u<p^k,Filled p a D k z u ∧ Clear p a D k z u:=by
  induction S generalizing n with
  | @found a z Q=>
    exact ⟨0,by simp,Q.filled small H tight (Nat.pow_pos (prime p).pos),by intro _ _ b hb;omega⟩
  | @step k a z i S ih=>
    have:=H.high_odd odd
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    rw [Nat.succ_sub_succ_eq_sub] at tight
    obtain ⟨u,hu,G,Q⟩:=ih (H.restrict i) (by omega) (by omega)
    exact ⟨put i u,put_lt i hu,G.up H,Q.up H G⟩

theorem earlyFull (odd:2<p) (pos:0<a) (H:Feasible p (a+k+2) n z)
    (P:Prefix p (a+k+2) t z) (v:¬Prefix p (a+k+2) (t+1) z)
    (kt:k≤t) (det:DecidedBy p (a+k+2) (k+1) (t+1) z)
    (tight:n≤heightIndex p (a+1)+(t+1+(k+1))):
    ∃u<p^(k+1),Filled p (a+k+1) (t+1) (k+1) z u ∧ Clear p (a+k+1) (t+1) (k+1) z u:=by
  apply (earlyPocket H P v kt det).protectedClass odd H (by omega)
  rwa [show a+k+1-(k+1)=a by omega]

theorem firstFull (odd:2<p) (pos:0<a) (H:Feasible p (a+t+2) n z)
    (P:Prefix p (a+t+2) t z) (v:¬Prefix p (a+t+2) (t+1) z)
    (tight:n≤heightIndex p (a+1)+2*(t+1)):
    ∃u<p^(t+1),Filled p (a+t+1) (t+1) (t+1) z u ∧ Clear p (a+t+1) (t+1) (t+1) z u:=by
  rw [two_mul] at tight
  exact earlyFull odd pos H P v (le_refl t) (fun _ _ _ _ X=>H.lip X) tight

#print axioms earlyFull
#print axioms firstFull

end Depth

end Torus.Pencil.Arbor
