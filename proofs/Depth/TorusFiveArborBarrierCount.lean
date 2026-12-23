import TorusFiveArborBarrierMove
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p
variable {c e j u v:ℕ}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

variable {U:Finset ℕ}
theorem reserve_silent (O:2<p) (H:Feasible p (a+t+2) n z)
    (Q:Silent p (a+t+1) D z): (reserve p a t D z).card=p^(t+1):=by
  have K:reserve p a t D z=range (p^(t+1)):=by
    ext x
    simp only [reserve,mem_filter,mem_range]
    refine ⟨fun L=>L.1,fun X=>⟨X,?_⟩⟩
    intro w W _ y Y j _ G
    rw [add_comm]
    exact Q.decide_more O H j w W y Y G
  rw [K,card_range]

theorem reserve_bound (O:2<p) (H:Feasible p (a+t+2) n z)
    (T:Tint p (a+t+2) t z f) (small:t<D) (R:U⊆range (p^t))
    (V:∀u∈U,Moving p a t D z f u):U.card≤(reserve p a t D z).card:=by
  induction t generalizing n z f U with
  | zero=>
    rcases U.eq_empty_or_nonempty with W|⟨u,M⟩
    · simp [W]
    have K:=card_le_card R
    rw [card_range,pow_zero] at K
    exact K.trans (reserve_zero O H T (V u M))
  | succ t ih=>
    have h:=H.high_odd O
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have J:reserve p a (t+1) D z⊆range (p^(t+1+1)):=filter_subset _ _
    rw [split_count J]
    simp_rw [←reserve_descend H.lip]
    by_cases M:∃i:F,Silent p (a+t+1) D (child z i)
    · obtain ⟨i,S⟩:=M
      have K:=card_le_card R
      rw [card_range,←reserve_silent (a:=a) (t:=t) O (H.restrict i) S] at K
      exact K.trans (single_le_sum (f:=fun i=>(reserve p a t D (child z i)).card)
        (fun _ _=>Nat.zero_le _) (mem_univ i))
    have E:Barren p D 1 (a+(t+1)+1) (n+1) z:=by
      refine ⟨H,by omega,?_⟩
      intro P
      cases P with
      | step i A=>
        cases A with
        | found S=>exact M ⟨i,S⟩
    rw [split_count R]
    apply sum_le_sum
    intro i _
    apply ih (H.restrict i) (T.down H.lip i) (by omega) (filter_subset _ _)
    intro u L
    exact (V _ (mem_filter.mp L).2).down E T small

theorem charge_splits (O:2<p) (H:Feasible p (a+t+2) n z)
    (P:Prefix p (a+t+2) t z) (R:U⊆range (p^t))
    (V:∀u∈U,splitAt p (a+t+2) t z u):
    U.card≤(eligible p t (a+t+2) z).card:=by
  obtain ⟨f,T⟩:=P.tint
  apply reserve_bound (D:=t+1) O H T (by omega) R
  intro u W
  obtain ⟨y,Y,G,N⟩:=V u W
  have X: u<p^(a+t+2):=(mem_range.mp (R W)).trans_le
    (Nat.pow_le_pow_right (prime p).pos (by omega))
  exact ⟨u,X,y,Y,Nat.ModEq.refl _,G,fun L=>N ((T.diff X Y).mp L),
    .inr (.inr ⟨by intro d L J;omega,by intro d L J;omega⟩)⟩

end Torus.Pencil.Arbor.Depth
