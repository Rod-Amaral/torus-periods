import TorusFiveArborTrailPower
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan


theorem prefixLimit (H:Feasible p (k+a) n z) (Q:Short p (k+a) (a+t+1) z)
    (K:Prefix p (k+a) t z) : k*(p-1)≤p^(a+1) := by
  let S:=range (p^(k+a))
  have C:Together p t z S:=fun x X y Y=>K x (mem_range.mp X) y (mem_range.mp Y)
  obtain ⟨x,_,F⟩:=path C ⟨0,mem_range.mpr (Nat.pow_pos (prime p).pos)⟩ a
  let T:=level p (a+t) z S x
  have B:p^k≤T.card:=by
    have L:=F a le_rfl
    rw [show S.card=p^a*p^k by rw [←pow_add,add_comm a k]; exact card_range _] at L
    exact Nat.le_of_mul_le_mul_left L (Nat.pow_pos (prime p).pos)
  have L:T⊆S:=filter_subset _ _
  apply powerLimit H L (safe Q L) _ B
  intro u U v V
  have I:=dvd_sub (mem_filter.mp V).2 (mem_filter.mp U).2
  rwa [sub_sub_sub_cancel_right] at I

theorem delayed (H:Feasible p m n z) (Q:Short p m (d+1) z)
    (K:Prefix p m t z) (L:t≤d) (M:d-t≤m) : (m-(d-t))*(p-1)≤p^(d-t+1) := by
  obtain ⟨a,R⟩:=Nat.exists_eq_add_of_le L
  rw [R, Nat.add_sub_cancel_left] at M ⊢
  obtain ⟨k,E⟩:=Nat.exists_eq_add_of_le M
  rw [E,Nat.add_sub_cancel_left]
  rw [E,add_comm a k] at H K Q
  rw [R,add_comm t a] at Q
  exact prefixLimit H Q K

theorem sevenTwoNine (H:Feasible 3 6 n z) (L:S⊆range (3^6)) (Q:Safe 3 6 d z S)
    (K:Together 3 d z S) : S.card ≤ 216 := by
  by_contra! R
  have B:=toll H L Q K R
  have A:bill 3 6 216=540:=by decide
  rw [A] at B
  norm_num at B
  omega

theorem twoFourThree (H:Feasible 3 5 n z) (L:S⊆range (3^5)) (Q:Safe 3 5 d z S)
    (K:Together 3 d z S) : S.card ≤ 81 := by
  by_contra! R
  have B:=toll H L Q K R
  have A:bill 3 5 81=216:=by decide
  rw [A] at B
  norm_num at B
  omega

end Torus.Chain.Canopy
