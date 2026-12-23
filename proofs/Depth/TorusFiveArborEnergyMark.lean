import TorusFiveArborEnergyBranch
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

/-- The output digit t varies within the class u modulo p^t. -/
def splitAt (p m t : ℕ) (z : ℕ → ℤ) (u : ℕ) :=
  ∃ x < p^m, u ≡ x [MOD p^t] ∧ ¬ (p:ℤ)^(t+1) ∣ z x - z u

omit [Fact p.Prime] in
theorem splitAt.choose (V : splitAt p m t z r) (R : r < p^m) (y : ℕ) :
    ∃ x < p^m, r ≡ x [MOD p^t] ∧ ¬ (p:ℤ)^(t+1) ∣ z x - z y := by
  by_cases D : (p:ℤ)^(t+1) ∣ z r - z y
  · obtain ⟨x,X,C,B⟩ := V
    refine ⟨x,X,C,fun H => B ?_⟩
    simpa using dvd_sub H D
  exact ⟨r,R,Nat.ModEq.refl _,D⟩

omit [Fact p.Prime] in
theorem diff_away {v : ℕ} (X : v ≡ x [MOD p^t]) (R : y ≡ r [MOD p^t])
    (J : j < t) (E : Exact p j ((v:ℤ)-y)) : Exact p j ((x:ℤ)-r) := by
  have B := Nat.modEq_iff_dvd.mp R.symm
  have A := Nat.modEq_iff_dvd.mp X
  rw [Nat.cast_pow] at A B
  have T := (pow_dvd_pow (p:ℤ) J).trans (dvd_add A B)
  rw [show (x:ℤ)-r = ((v:ℤ)-y) + (x-v+(y-r)) by ring]
  exact ⟨dvd_add E.1 ((pow_dvd_pow _ (by omega:j≤j+1)).trans T),
    fun D => E.2 ((dvd_add_left T).mp D)⟩

theorem all_orders (H : Lip p z) (M : t < m) (R : U ⊆ range (p^t))
    (V : ∀ u ∈ U, splitAt p m t z u)
    (X : r ∈ tiles p t 1 (U.filter (rich p t U))) (J : j ≤ t) :
    ∃ x < p^m, Exact p j ((x:ℤ)-r) ∧ ¬ (p:ℤ)^(t+1) ∣ z x - z r := by
  obtain ⟨_,Q⟩ := tiles.mem.mp X
  obtain ⟨A,B⟩ := mem_filter.mp Q
  have K (u) (I : u ∈ U) : u < p^m :=
    (mem_range.mp (R I)).trans_le (Nat.pow_le_pow_right (prime p).pos M.le)
  rcases J.eq_or_lt with E|J
  · subst j
    obtain ⟨x,Y,D,N⟩ := (V _ A).choose (K _ A) r
    have I := Nat.modEq_iff_dvd.mp ((same_residue r).symm.trans D)
    rw [Nat.cast_pow] at I
    exact ⟨x,Y,⟨I,fun Z => N (H Z)⟩,N⟩
  obtain ⟨v,W,F⟩ := B j J
  obtain ⟨x,Y,D,N⟩ := (V _ W).choose (K _ W) r
  exact ⟨x,Y,diff_away D (same_residue r) J F,N⟩

theorem deep_class (O : 2<p) (H : Feasible p (t+1+(a+1)) n z)
    (P : Prefix p (t+1+(a+1)) t z) (R : U ⊆ range (p^t))
    (V : ∀ u ∈ U, splitAt p (t+1+(a+1)) t z u)
    (X : r ∈ tiles p t 1 (U.filter (rich p t U))) :
    DeepAt p (t+1) (t+1+(a+1)) (t+1) z r := by
  have L := (tiles.mem.mp X).1
  have B := H
  rw [show t+1+(a+1) = a+(t+1)+1 by omega] at B
  obtain ⟨g,_,D,_,_,C⟩ := extremal O B L
  rw [show a+(t+1)+1 = t+1+(a+1) by omega] at D
  by_cases J : t+1 ≤ g
  · intro x A Y u W b K I
    exact (pow_dvd_pow _ (by omega:b+(t+1)≤b+g)).trans (D x A Y u W b K I)
  obtain ⟨x,Y,E,N⟩ := all_orders H.lip (by omega) R V X (Nat.sub_le t g)
  have Z : r < p^(t+1+(a+1)) :=
    L.trans_le (Nat.pow_le_pow_right (prime p).pos (by omega))
  apply False.elim
  apply C x (by rwa [show a+(t+1)+1=t+1+(a+1) by omega]) _ (by omega) E
  rw [Nat.sub_add_cancel (by omega : g ≤ t)]
  exact ⟨P _ Z _ Y,N⟩

#print axioms deep_class
end Torus.Chain.Canopy.Energy
