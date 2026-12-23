import TorusFiveArborCollapseGrowth
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

namespace Collapse

open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.PrimeBudget
variable {h j₀ k₀:ℕ}

theorem separated_bound (hp:p.Prime) (ha:2≤a) (L:h+(if p=2 then 2 else 1)≤a)
    {f:Fin k→Point} {V:Finset (Fin k)} (H:Cap (p^a) (p^(a+h)) f)
    (S:Clean p a f V):2*V.card+edge p a≤2*p^a:=by
  by_contra! R
  by_cases F:p=3 ∧ a=3
  · obtain ⟨rfl,rfl⟩:=F
    have B:edge 3 3=10:=by decide
    simp only [show (3:ℕ)≠2 by decide,↓reduceIte] at L
    have T:=toll hp (by omega) H S (by omega:22<V.card)
    have E:bill 3 3 22=26:=by decide
    rw [E] at T
    omega
  have B:=balance hp ha F L
  have P:=Nat.pow_le_pow_right hp.pos (show a/2≤a-a/2 by omega)
  have Q:=Nat.pow_pos hp.pos (n:=a/2)
  have M:=Nat.pow_pos hp.pos (n:=a-a/2)
  have U:=Nat.pow_le_pow_right hp.pos (Nat.sub_le a (a/2))
  rw [edge,Offset.Pool.Full.Threshold.boundary] at R
  have T:=toll hp (by omega) H S (by omega:p^a-p^(a-a/2)<V.card)
  unfold weight at B
  omega

theorem low (hp:p.Prime) (ha:2≤a) (L:h+(if p=2 then 2 else 1)≤a):
    tau (p^a) (p^(a+h))+edge p a≤2*p^a:=by
  by_contra! R
  obtain ⟨f,H⟩:=tau_spec (Nat.pow_pos hp.pos (n:=a)) (Nat.pow_pos hp.pos (n:=a+h))
  obtain ⟨V,_,K,S⟩:=larger_sheet (at_power hp ha H (V:=univ) (by simpa using R))
  rw [card_univ,Fintype.card_fin] at K
  have:=separated_bound hp ha L H S
  omega

theorem below (hp:p.Prime) (ha:2≤a) (L:b+(if p=2 then 2 else 1)≤2*a):
    tau (p^a) (p^b)+edge p a≤2*p^a:=by
  by_cases W:a≤b
  · obtain ⟨h,rfl⟩:=Nat.exists_eq_add_of_le W
    exact low hp ha (by omega)
  have X:=Nat.pow_le_pow_right hp.pos (show b+1≤a by omega)
  rw [pow_succ'] at X
  have Y:=swapBound (Nat.pow_pos hp.pos (n:=a)) (Nat.pow_pos hp.pos (n:=b))
  have R:=Nat.mul_le_mul_right (p^b) hp.two_le
  have:=small_edge hp ha
  omega

theorem gap (hp:p.Prime) (ha:2≤a) (hn:0<n)
    (L:n.factorization p+(if p=2 then 2 else 1)≤2*a):
    tau (p^a) n+edge p a≤2*p^a:=by
  rw [primaryOnly hp a hn]
  exact below hp ha L

end Collapse


end Crossing

end Torus.Projection.Energy.Fill
