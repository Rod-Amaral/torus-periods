import TorusFiveArborEnergyWitness
namespace Torus.Chain.Canopy.Energy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.PrimeBudget
open scoped Classical
open Torus.Compression.Pivot.Majority.Rays.Fan
variable {ι : Type} {p a d b k j m n h t : ℕ} {u v : ι}
variable {f : ι → Point}
variable {S U : Finset ℕ} {x y r g c : ℕ} {z : ℕ → ℤ}
variable [Fact p.Prime] {s : ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Pencil.Arbor.Depth Torus.Chain.Divide Jump

def starts (p d k g : ℕ) (z : ℕ → ℤ) (r : ℕ) :=
  DeepAt p d (d+k) g z r ∧ ¬DeepAt p d (d+k) (g+1) z r

omit [Fact p.Prime] in
theorem starts.lower (B : starts p d k g z r) (L : DeepAt p d (d+k) t z r) : t ≤ g := by
  by_contra! R
  apply B.2
  intro x X W y Y j J G
  exact (pow_dvd_pow _ (show j+(g+1) ≤ j+t by omega)).trans (L x X W y Y j J G)

theorem starts.wall (O : 2<p) (H : Feasible p (d+(a+1)) n z) (R : r < p^d)
    (B : starts p d (a+1) g z r) :
    d+g+2*(a+1) ≤ n ∧ Torus.Pencil.Arbor.Depth.Clear p (a+d) g d z r := by
  rw [show d+(a+1)=a+d+1 by omega] at H
  obtain ⟨v,V,D,N,_,C⟩ := extremal O H R
  rw [show a+d+1=d+(a+1) by omega] at D N
  have E := B.lower D
  have L := starts.lower (show starts p d (a+1) v z r from ⟨D,N⟩) B.1
  rwa [le_antisymm L E, and_iff_right V]

omit [Fact p.Prime] in
theorem same_residue (x : ℕ) : x % p^d ≡ x [MOD p^d] :=
  by simp [Nat.ModEq]

omit [Fact p.Prime] in
theorem exact_replace {u v w : ℤ} (E : Exact p j (v-u)) (R : (p:ℤ)^(j+1) ∣ u-w) :
    Exact p j (v-w) := by
  rw [show v-w=v-u+(u-w) by ring]
  exact ⟨dvd_add E.1 ((pow_dvd_pow _ (by omega:j≤j+1)).trans R),
    fun D => E.2 ((dvd_add_left R).mp D)⟩

theorem starts.compare (B : starts p d k g z (x % p^d)) (X : x < p^(d+k)) :
    (p:ℤ)^(d+g) ∣ z x - z (x % p^d) := by
  have L := Nat.mod_lt x (Nat.pow_pos (prime p).pos (n:=d))
  have V := L.trans_le (Nat.pow_le_pow_right (prime p).pos (Nat.le_add_right d k))
  exact B.1 _ V (Nat.ModEq.refl _) x X d le_rfl (by
    rw [←Int.natCast_pow,←Nat.modEq_iff_dvd]
    exact same_residue x)

theorem exclusion (O : 2<p) (H : Feasible p (d+(a+1)) n z)
    (Y : ∀ r ∈ U, starts p d (a+1) g z r) :
    Avoid d g z (1:ZMod p) (tiles p d (a+1) U) := by
  intro x X y V
  obtain ⟨R,J⟩ := tiles.mem.mp X
  have A := (tiles.mem.mp V).1
  have B := Y _ J
  have W := (B.wall O H (Nat.mod_lt x (Nat.pow_pos (prime p).pos))).2
  rw [show d+(a+1) = a+d+1 by omega] at A
  rintro ⟨j,L,E,M⟩
  have Z : (p:ℤ)^(j+1) ∣ (x:ℤ)- ↑(x%p^d) := by
    apply (pow_dvd_pow _ L).trans
    rw [←Int.natCast_pow,←Nat.modEq_iff_dvd]
    exact same_residue x
  apply W _ A _ L (exact_replace E Z)
  apply exact_replace _ ((pow_dvd_pow _ (show j+g+1 ≤ d+g by omega)).trans
    (B.compare R))
  refine ⟨?_,fun D => Torus.Chain.no_deep one_ne_zero E ?_ M⟩
  · apply (M.of_dvd (pow_dvd_pow _ (show j+g ≤ j+1+g by omega))).dvd_iff.mpr
    rw [mul_assoc,add_comm j,pow_add]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right E.1 _)
  · rwa [show j+1+g=j+g+1 by omega]

end Torus.Chain.Canopy.Energy
