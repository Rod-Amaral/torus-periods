import TorusFiveArborBarrierStep
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p
variable {c e j u v:ℕ}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

theorem finish_levels (O:2<p) (H:Feasible p (a+2) (n+1) z) (T:Tint p (a+2) 0 z f)
    (X:x<p^(a+2)) (Y:y<p^(a+2)) (N:f x≠f y)
    (U:OpenLevels p (a+1) 0 D z f (f x)):DeepAt p 1 (a+2) D z x:=by
  obtain ⟨i,x,X₁,rfl⟩:=breakdown X
  obtain ⟨l,y,Y₁,rfl⟩:=breakdown Y
  have K (r:F) (u v:ℕ) (I:u<p^(a+1)) (J:v<p^(a+1)):f (put r u)=f (put r v):=by
    apply (T.diff (put_lt r I) (put_lt r J)).mpr
    apply H.lip
    rw [dx,pow_one]
    exact dvd_mul_right _ _
  have B:l≠i:=by rintro rfl; exact N (K _ _ _ X₁ Y₁)
  have S:Silent p a D (child z i):=by
    apply spareChain (H.restrict i)
    intro j J
    have V:RoomAt p a j (child z i) (f ∘ put i) (f (put i x)):=by
      cases j with
      | zero=>exact T.open_at H B Y₁ N.symm
      | succ j=>exact (U _ (by omega) J).down H.lip i
    exact V.fill (fun w W=>K i w x W X₁)
  apply (at_child (a:=0) H.lip i).mpr
  intro u I _ v J d _ M
  rw [add_comm]
  exact S.decide_more O (H.restrict i) d u I v J M

theorem Survives.pair (O:2<p) (E:Barren p D t (a+t+1) n z)
    (T:Tint p (a+t+2) t z f) (small:t<D)
    (X:x<p^(a+t+2)) (Y:y<p^(a+t+2)) (G:x≡y [MOD p^t]) (N:f x≠f y)
    (U:Survives p (a+t+1) t D z f (f x) (f y)):
    DeepAt p (t+1) (a+t+2) D z x ∨ DeepAt p (t+1) (a+t+2) D z y:=by
  induction t generalizing n x y z f with
  | zero=>
    have H:=E.good.raise_height (Nat.le_succ n)
    rcases U with V|V|⟨V,_⟩
    · exact .inl (finish_levels O H T X Y N V.1)
    · exact .inr (finish_levels O H T Y X N.symm V.1)
    exact .inl (finish_levels O H T X Y N V)
  | succ t ih=>
    have J:=E.good.high_odd O
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    obtain ⟨i,x,X₁,rfl⟩:=breakdown X
    obtain ⟨l,y,Y₁,rfl⟩:=breakdown Y
    have M:=put_first G
    subst l
    have P:Present p (a+t+2) (f ∘ put i) (f (put i x)):=⟨x,X₁,rfl⟩
    have Q:Present p (a+t+2) (f ∘ put i) (f (put i y)):=⟨y,Y₁,rfl⟩
    have V:=U.step E T P Q N small
    rw [at_child E.good.lip,at_child E.good.lip]
    exact ih (E.down i) (T.down E.good.lip i) (by omega) X₁ Y₁ ((put_same _ _ _ _).mp G) N V

end Torus.Pencil.Arbor.Depth
