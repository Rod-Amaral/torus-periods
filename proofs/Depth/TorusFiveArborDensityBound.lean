import TorusFiveArborDensityPick
namespace Torus.Pencil.Arbor.Depth.Density
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

omit [Fact p.Prime] in
theorem basic (f:ℕ→F) (A:F) (a:ℕ):groupSize p a f A≤p^a:=
  (card_filter_le _ _).trans (card_range _).le


theorem full (T:Settled p (a+1) 1 f A) (L:(p-1)*p^a<groupSize p (a+1) f A):
    Solid p (a+1) f A:=by
  intro x X
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  have K:=single (fun j:F=>groupSize p a (f ∘ put j) A)
    (u:=p^a) (fun _=>basic _ _ _) i
  rw [count] at L
  have N:0<groupSize p a (f ∘ put i) A:=by omega
  obtain ⟨v,V⟩:=card_pos.mp N
  obtain ⟨V,C⟩:=mem_filter.mp V
  exact T _ (put_lt i (mem_range.mp V)) _ X (by rw [dx,pow_one];exact dvd_mul_right _ _) C

theorem limit (J:0<a) (H:Feasible p (a+1+b) n z)
    (K:n≤heightIndex p (a+1)+d+b) (P:PartialPrefix p (a+1+b) d z f A)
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
    obtain ⟨u,W,D⟩:=H.half J B K R
    have Q:=U u W (V u W)
    have G:=basic f A (a+1)
    rw [pow_succ'] at G
    have Y:(p-2)*p^a+2*p^a=p*p^a:=by rw [←add_mul,Nat.sub_add_cancel (prime p).two_le]
    omega
  | succ b ih=>
    by_contra! L
    have D:=max_lt_iff.mp L
    rw [show a+b.succ=a+1+b by omega] at D
    have Q:=(index_le p (show 0<a+1+b.succ by omega)).trans (H.index_le (by omega))
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    obtain ⟨i,X⟩:=peak f A (a+1+b)
    have E:=descend H.lip P D.1 D.2 U i
    have V:=ih (n:=n) (w:=w/p) (H.restrict i) (by omega) E (T.down i) (by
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
      simpa only [one_mul] using scale X B
    exact scale X D.2

end Torus.Pencil.Arbor.Depth.Density
