import TorusFiveArborConcordLimit
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p

variable {c K:ℕ}

theorem Silent.decide_more (S:Silent p a D z) (odd:2<p) (H:Feasible p (a+1) n z) (b:ℕ):
    DecidedBy p (a+1) b (D+b) z:=by
  obtain ⟨_,w,_,W,E⟩:=S.strip odd H
  intro x X y Y V
  rw [E x X y Y,pow_add]
  exact mul_dvd_mul_left _ (W.lip V)

theorem Match.deep_tower (M:Match p (a+1) D z i l)
    (odd:2<p) (H:Feasible p (a+2) (2*(a+1)+c+D+1) z) (li:l≠i)
    (pos:0<D) (small:b≤a+1)
    (bound:∀v:ℕ,a+2-b≤v → v≤a+1 → 2*v+c≤heightIndex p v)
    (I₁:Silent p a D (child z i)) (L:Silent p a D (child z l)):
    Match p (a+1) (D+b) z i l:=by
  induction b with
  | zero=>exact M
  | succ b ih=>
    have T:=ih (by omega) (fun v j k=>bound v (by omega) k)
    have U:=bound (a-b+1) (by omega) (by omega)
    rw [show D+b=D+b-1+1 by omega] at T
    rw [show D+b.succ=D+b-1+2 by omega]
    apply T.advance odd H li (k:=b) (by omega) (by omega) (by omega)
    · rw [show D+b-1+1=D+b by omega]
      exact I₁.decide_more odd (H.restrict i) _
    rw [show D+b-1+1=D+b by omega]
    exact L.decide_more odd (H.restrict l) _

theorem Silent.long (S:Silent p a D z) (odd:2<p)
    (H:Feasible p (a+1) (n+D) z) (P:Prefix p (a+1) (D+b) z):
    ∃w,Feasible p (a+1) n w ∧ Prefix p (a+1) b w:=by
  obtain ⟨_,w,Y,W,E⟩:=S.strip odd H
  cases Nat.add_right_cancel Y
  refine ⟨w,W,?_⟩
  intro x X y T
  have U:=P x X y T
  rw [E x X y T,pow_add] at U
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))).mp U

theorem deep_limit {i l:ZMod 3} (M:Match 3 (a+1) D z i l)
    (H:Feasible 3 (a+2) (2*(a+1)+c+D+1) z) (li:l≠i)
    (pos:0<D) (kp:0<K) (ks:K≤a+1)
    (bound:∀v:ℕ,K≤v → v≤a+1 → 2*v+c≤heightIndex 3 v)
    (I₁:Silent 3 a D (child z i)) (L:Silent 3 a D (child z l)):
    3+2*(a+1)<4*3^(3*(K-1+c)+4):=by
  have Y:=M.deep_tower (b:=a+2-K) (by decide) H li pos (by omega)
    (fun v j k=>bound v (by omega) k) I₁ L
  rw [show D+(a+2-K)=D+(a+1-K)+1 by omega] at Y
  obtain ⟨w,W,T⟩:=I₁.long (by decide) (H.restrict i) (Y.internal H.lip)
  have G:=(Torus.Chain.Canopy.Last.Three.Digit.prefix_bound W T).2
  rwa [show a+c-(a+1-K)=K-1+c by omega] at G

end Torus.Pencil.Arbor.Depth
