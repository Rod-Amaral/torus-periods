import TorusFiveArborBarrierPair
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p
variable {c e j u v:ℕ}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

theorem price_pair (O:2<p) (H:Feasible p (a+t+2) n z)
    (Q:n≤heightIndex p (a+2)+2*t)
    (P:Prefix p (a+t+2) t z) (X:x<p^(a+t+2)) (Y:y<p^(a+t+2))
    (G:x≡y [MOD p^t]) (N:¬(p:ℤ)^(t+1)∣z y-z x):
    DeepAt p (t+1) (a+t+2) (t+1) z x ∨ DeepAt p (t+1) (a+t+2) (t+1) z y:=by
  obtain ⟨f,T⟩:=P.tint
  have E:Barren p (t+1) t (a+t+1) n z:=by
    apply no_pocket O H (by omega)
    rw [show a+t+1-t+1=a+2 by omega]
    omega
  have N':f x≠f y:=fun J=>N ((T.diff X Y).mp J)
  apply Survives.pair O E T (by omega) X Y G N'
  exact .inr (.inr ⟨by intro d L W;omega,by intro d L W;omega⟩)

def Moving (p a t D:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p) (u:ℕ):Prop:=
  ∃x<p^(a+t+2),∃y<p^(a+t+2),u≡x [MOD p^t] ∧ u≡y [MOD p^t] ∧ f x≠f y ∧
    Survives p (a+t+1) t D z f (f x) (f y)

noncomputable def reserve (p a t D:ℕ) (z:ℕ→ℤ):Finset ℕ:=
  (range (p^(t+1))).filter (DeepAt p (t+1) (a+t+2) D z)

theorem Moving.down (M:Moving p a (t+1) D z f (put i u))
    (E:Barren p D 1 (a+(t+1)+1) (n+1) z) (T:Tint p (a+(t+1)+2) (t+1) z f)
    (small:t+1<D):Moving p a t D (child z i) (f ∘ put i) u:=by
  obtain ⟨x,X,y,Y,G,J,N,U⟩:=M
  obtain ⟨l,x₁,X₁,rfl⟩:=breakdown X
  obtain ⟨r,y₁,Y₁,rfl⟩:=breakdown Y
  have Z:=put_first G
  have V:=put_first J
  subst l r
  have P:Present p (a+t+2) (f ∘ put i) (f (put i x₁)):=⟨x₁,X₁,rfl⟩
  have Q:Present p (a+t+2) (f ∘ put i) (f (put i y₁)):=⟨y₁,Y₁,rfl⟩
  exact ⟨x₁,X₁,y₁,Y₁,(put_same _ _ _ _).mp G,(put_same _ _ _ _).mp J,N,
    U.step E T P Q N small⟩

theorem reserve_descend (L:Lip p z) (i:F) (a t D:ℕ):
    reserve p a t D (child z i)=Torus.Chain.Canopy.Energy.descend p (t+1) (reserve p a (t+1) D z) i:=by
  ext x
  simp only [reserve,Torus.Chain.Canopy.Energy.descend,mem_filter,mem_range,at_child L]
  exact ⟨fun ⟨X,V⟩=>⟨X,put_lt i X,V⟩,fun ⟨X,_,V⟩=>⟨X,V⟩⟩

theorem reserve_zero (O:2<p) (H:Feasible p (a+2) n z) (T:Tint p (a+2) 0 z f)
    (M:Moving p a 0 D z f u):0<(reserve p a 0 D z).card:=by
  obtain ⟨x,X,y,Y,_,_,N,U⟩:=M
  have J:DeepAt p 1 (a+2) D z x ∨ DeepAt p 1 (a+2) D z y:=by
    have H':=H.raise_height (Nat.le_succ n)
    rcases U with V|V|⟨V,_⟩
    · exact .inl (finish_levels O H' T X Y N V.1)
    · exact .inr (finish_levels O H' T Y X N.symm V.1)
    exact .inl (finish_levels O H' T X Y N V)
  have g (k:ℕ) (B:DeepAt p 1 (a+2) D z k):0<(reserve p a 0 D z).card:=by
    have G:k%p^1≡k [MOD p^1]:=by simp [Nat.ModEq]
    exact card_pos.mpr ⟨k%p^1,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (prime p).pos)),
      fun x X W=>B x X (G.symm.trans W)⟩⟩
  exact J.elim (g _) (g _)
end Torus.Pencil.Arbor.Depth
