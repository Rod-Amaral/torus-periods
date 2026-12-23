import TorusFiveArborEnergyMissing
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

omit [Fact p.Prime] in
theorem not_high (B : DeepAt p d m g z r)
    (Q : ¬DeepAt p d m t z r) : g < t := by
  by_contra! L
  apply Q
  intro x X W y Y i I A
  exact (pow_dvd_pow _ (show i+t ≤ i+g by omega)).trans (B x X W y Y i I A)

theorem low_block (O : 2<p) (H : Feasible p (t+1+(a+1)) n z)
    (P : Prefix p (t+1+(a+1)) t z) (L : r < p^(t+1))
    (V : splitAt p (t+1+(a+1)) t z x) (A : x < p^t) (B : x ≡ r [MOD p^t])
    (D : ¬DeepAt p (t+1) (t+1+(a+1)) (t+1) z r) :
    ∃ j<t, ∀ y<p^(t+1+(a+1)), Exact p j ((y:ℤ)-x) → (p:ℤ)^(t+1) ∣ z y-z r := by
  have K := H
  rw [show t+1+(a+1) = a+(t+1)+1 by omega] at K
  obtain ⟨g,_,G,_,_,C⟩ := extremal O K L
  rw [show a+(t+1)+1=t+1+(a+1) by omega] at G
  have J := not_high G D
  have U : r < p^(t+1+(a+1)) :=
    L.trans_le (Nat.pow_le_pow_right (prime p).pos (by omega))
  have Z (y) (Y : y<p^(t+1+(a+1))) (E : Exact p (t-g) ((y:ℤ)-r)) :
      (p:ℤ)^(t+1) ∣ z y-z r := by
    by_contra W
    apply C _ (by rwa [show a+(t+1)+1=t+1+(a+1) by omega]) _ (by omega) E
    rw [Nat.sub_add_cancel (by omega:g≤t)]
    exact ⟨P _ U _ Y,W⟩
  have I : t-g < t := by
    by_contra! Q
    obtain ⟨y,Y,F,E⟩ := V.choose
      (A.trans_le (Nat.pow_le_pow_right (prime p).pos (by omega))) r
    apply E (Z _ Y ?_)
    rw [show t-g=t by omega]
    have T := Nat.modEq_iff_dvd.mp (B.symm.trans F)
    rw [Nat.cast_pow] at T
    exact ⟨T,fun G => E (H.lip G)⟩
  exact ⟨_,I,fun y Y E => Z y Y (diff_away (Nat.ModEq.refl y) B I E)⟩

theorem absent (V : ∀ u ∈ U, splitAt p m t z u) (R : U ⊆ range (p^t)) (J : j<t) (M : t≤m)
    (E : ∀ y<p^m, Exact p j ((y:ℤ)-x) → (p:ℤ)^(t+1) ∣ z y-z r) :
    ¬branches p j U x := by
  rintro ⟨v,W,F⟩
  obtain ⟨y,Y,I,G⟩ := (V _ W).choose
    ((mem_range.mp (R W)).trans_le (Nat.pow_le_pow_right (prime p).pos M)) r
  exact G (E _ Y (diff_away I (Nat.ModEq.refl x) J F))

end Torus.Chain.Canopy.Energy
