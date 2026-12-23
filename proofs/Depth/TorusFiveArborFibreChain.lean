import TorusFiveArborFibreContact
namespace Torus.Pencil.Arbor.Depth.Fibre
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ : ZMod p}
variable {U V:Finset ℕ}
local notation "F" => ZMod p
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {g:ℕ→ℤ} {D:ℕ}

theorem linked (odd:2<p) (H:Feasible p (m+(a+1)) (m+n) z) (X:x<p^m)
    (C:∀d<D,Contact p m (a+1) d z x)
    (G:Feasible p (a+1) n g) (E:∀u v:ℕ,z (x+p^m*v)-z (x+p^m*u)=(p:ℤ)^m*(g v-g u)):
    (∀d<D,Room p a d g) ∧ Flat p m (a+1) D z x:=by
  induction D with
  | zero=>
    refine ⟨fun _ h=>by omega,?_⟩
    intro v _
    simpa only [add_zero,mul_zero] using
      (show (p:ℤ)^m∣z (x+p^m*v)-z (x+p^m*0) by rw [E];exact dvd_mul_right _ _)
  | succ D ih=>
    obtain ⟨T,F₁⟩:=ih (fun d J=>C d (by omega))
    have L:∀d<D+1,Room p a d g:=by
      intro d J
      by_cases W:d=D
      · subst d;exact room H.free E X F₁ (C D J)
      exact T d (by omega)
    refine ⟨L,?_⟩
    intro v V
    have B:=(spareChain G L).decide_more odd G 0 0 (Nat.pow_pos (prime p).pos) v V (by simp)
    rw [add_zero] at B
    have K:=E 0 v
    rw [mul_zero,add_zero] at K
    rw [K,pow_add]
    exact mul_dvd_mul_left _ B

theorem descent (odd:2<p) (H:Feasible p (m+(a+1)) (m+n) z) (X:x<p^m)
    (C:∀d<D,Contact p m (a+1) d z x):
    ∃n' g,n'+D=n ∧ Feasible p (a+1) n' g ∧
      ∀u<p^(a+1),∀v<p^(a+1),z (x+p^m*v)-z (x+p^m*u)=(p:ℤ)^(m+D)*(g v-g u):=by
  obtain ⟨w,W,E⟩:=zoom H X
  have K:=spareChain W (linked odd H X C W E).1
  obtain ⟨n',g,N,G,P⟩:=K.strip odd W
  exact ⟨n',g,N,G,fun u U v V=>by rw [E,P u U v V,pow_add,mul_assoc]⟩

theorem bound (odd:2<p) (H:Feasible p (m+(a+1)) (m+n) z)
    (P:0<a) (X:x<p^m) (C:∀d<D,Contact p m (a+1) d z x):
    heightIndex p (a+1)+D≤n:=by
  obtain ⟨g,G,E⟩:=zoom H X
  exact Room.price P G (linked odd H X C G E).1

end Torus.Pencil.Arbor.Depth.Fibre
