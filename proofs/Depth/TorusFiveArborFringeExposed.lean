import TorusFiveArborDensityAll
import TorusFiveArborConcordSparse
import TorusFiveArborBarrierPair
namespace Torus.Pencil.Arbor.Depth.Fringe
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

variable {D K c : ℕ}
open Torus.Pencil.Arbor.Depth.Density

theorem exposed (E:Barren p D b (a+b) n z)
    (J:d<D) (U₀:OpenLevels p (a+b) d D z f A) (P:PartialPrefix p (a+1+b) d z f A)
    (T:Settled p (a+1+b) (b+1) f A) (R:ρ≠0)
    (U:∀x<p^(a+1+b),f x=A → load (a+1+b) d ρ z x≤w):
    groupSize p (a+1+b) f A ≤
    max ((p-1)*p^(a+b)+w) ((p-2)*p^(a+b)+4*w):=by
  induction b generalizing z n f w with
  | zero=>
    simp only [Nat.add_zero] at *
    by_contra! L
    have V:=full T (lt_of_le_of_lt (Nat.le_add_right _ w) (max_lt_iff.mp L).1)
    have B:Prefix p (a+1) d z:=fun u W v D=>P _ W (V _ W) _ D (V _ D)
    have H:=E.good
    obtain ⟨u,W,D⟩:=(B.dichotomy H.lip ρ).resolve_left (by
      intro N
      apply E.reject (k:=D-(d+1)) (by omega) B R N
      intro j Q
      exact (U₀ (d+1+j) (by omega) (by omega)).fill V)
    have Q:=U u W (V u W)
    have G:=basic f A (a+1)
    rw [pow_succ'] at G
    have Y:(p-2)*p^a+2*p^a=p*p^a:=by rw [←add_mul,Nat.sub_add_cancel (prime p).two_le]
    omega
  | succ b ih=>
    by_contra! L
    have H:=E.good
    rw [show a+b.succ+1=a+1+b.succ by omega] at H
    have D:=max_lt_iff.mp L
    rw [show a+b.succ=a+1+b by omega] at D
    have Q:=(index_le p (show 0<a+1+b.succ by omega)).trans (H.index_le (by omega))
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    obtain ⟨i,X⟩:=peak f A (a+1+b)
    have Z:=Density.descend H.lip P D.1 D.2 U i
    have V:=ih (n:=n) (w:=w/p) (E.down i)
      (fun e L K=>(U₀ e L K).down H.lip i) Z (T.down i) (by
      intro x Y C
      have W:=U _ (put_lt i Y) C
      rw [←Nat.add_assoc,load_step H.lip] at W
      apply (Nat.le_div_iff_mul_le (prime p).pos).mpr
      rw [mul_comm]
      exact le_trans (Nat.le_add_left _ _) W)
    apply V.not_gt
    have G:p^(a+1+b)=p^(a+b+1):=by congr 1;omega
    rw [G] at D
    apply max_lt
    · have B:=D.1
      rw [←one_mul w] at B
      simpa only [one_mul] using Density.scale X B
    exact Density.scale X D.2

end Torus.Pencil.Arbor.Depth.Fringe
