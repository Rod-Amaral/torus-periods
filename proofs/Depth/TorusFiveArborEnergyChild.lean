import TorusFiveArborEnergyBlock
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

noncomputable def eligible (p t m : ℕ) (z : ℕ → ℤ) :=
  (range (p^(t+1))).filter (DeepAt p (t+1) m (t+1) z)

theorem one_child (O : 2<p) (H : Feasible p (t+1+(a+1)) n z)
    (P : Prefix p (t+1+(a+1)) t z) (R : U ⊆ range (p^t))
    (V : ∀ u ∈ U, splitAt p (t+1+(a+1)) t z u)
    (X : x ∈ U) (L : gaps p t U x < 2) :
    x ∈ (eligible p t (t+1+(a+1)) z).image (fun r => r % p^t) := by
  by_contra W
  have K := mem_range.mp (R X)
  have A (r) (Q : r < p^(t+1)) (B : x ≡ r [MOD p^t]) :
      ∃ j<t, ∀ y<p^(t+1+(a+1)), Exact p j ((y:ℤ)-x) → (p:ℤ)^(t+1) ∣ z y-z r := by
    apply low_block O H P Q (V x X) K B
    intro D
    apply W
    exact mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_range.mpr Q,D⟩,
      (show r % p^t = x % p^t from B.symm).trans (Nat.mod_eq_of_lt K)⟩
  have E : x < p^(t+1) := K.trans_le (Nat.pow_le_pow_right (prime p).pos (by omega))
  obtain ⟨i,I,J⟩ := A x E (Nat.ModEq.refl _)
  obtain ⟨u,_,T,N⟩ := V x X
  let r := u % p^(t+1)
  have G : r ≡ u [MOD p^(t+1)] := same_residue _
  have B := T.trans (G.symm.of_dvd (pow_dvd_pow _ (Nat.le_succ t)))
  obtain ⟨j,F,Q⟩ := A r (Nat.mod_lt _ (Nat.pow_pos (prime p).pos)) B
  have D : i ≠ j := by
    rintro rfl
    obtain ⟨y,Y,M⟩ := all_rich (mem_range.mpr K) _ I
    have Z := (mem_range.mp Y).trans_le (Nat.pow_le_pow_right (prime p).pos
      (show t ≤ t+1+(a+1) by omega))
    have U' := Nat.modEq_iff_dvd.mp G
    rw [Nat.cast_pow] at U'
    apply N
    have A' := dvd_sub (J y Z M) (Q y Z M)
    convert dvd_add A' (H.lip U') using 1
    ring
  have C : ({i,j} : Finset ℕ) ⊆ (range t).filter (fun l => ¬branches p l U x) := by
    intro l A'
    rcases mem_insert.mp A' with rfl|W'
    · exact mem_filter.mpr ⟨mem_range.mpr I,absent V R I (by omega) J⟩
    rw [mem_singleton.mp W']
    exact mem_filter.mpr ⟨mem_range.mpr F,absent V R F (by omega) Q⟩
  have L' := card_le_card C
  rw [card_pair D] at L'
  exact L.not_ge L'

theorem split_le (O : 2<p) (H : Feasible p (t+1+(a+1)) n z)
    (P : Prefix p (t+1+(a+1)) t z) (R : U ⊆ range (p^t))
    (V : ∀ u ∈ U, splitAt p (t+1+(a+1)) t z u) :
    p^2*U.card ≤ p^t + p^2*(eligible p t (t+1+(a+1)) z).card := by
  have L : (U.filter (fun x => ¬2 ≤ gaps p t U x)) ⊆
      (eligible p t (t+1+(a+1)) z).image (fun r => r % p^t) := by
    intro x X
    exact one_child O H P R V (mem_filter.mp X).1 (lt_of_not_ge (mem_filter.mp X).2)
  have J := (card_le_card L).trans card_image_le
  have Q := Nat.add_le_add (sparse_count R 2) (Nat.mul_le_mul_left (p^2) J)
  rwa [←mul_add,card_filter_add_card_filter_not] at Q

#print axioms split_le
end Torus.Chain.Canopy.Energy
