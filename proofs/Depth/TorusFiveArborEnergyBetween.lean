import TorusFiveArborEnergyTiles
namespace Torus.Chain.Canopy.Energy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.PrimeBudget
open scoped Classical
open Torus.Compression.Pivot.Majority.Rays.Fan
variable {ι : Type} {p a d b k j m n h t : ℕ} {u v : ι}
variable {f : ι → Point}
variable {S U : Finset ℕ} {x y r g c : ℕ} {z : ℕ → ℤ}
variable [Fact p.Prime] {s : ZMod p}
open Torus.Pencil.Arbor.Depth.Orders

theorem shadow (T : Together p g z S) (B : Avoid d g z s S) :
    early p d (fun x : ↥S => patch p g z x) univ := by
  intro j J
  let L := low p g (translate p g s z)
  have E (i:ℕ) : L i = low p g z i - s.val*i := by
    have W : (p:ℤ)^g ≠ 0 := pow_ne_zero g (Int.natCast_ne_zero.mpr (prime p).ne_zero)
    unfold L
    rw [low,translate,mul_assoc,sub_eq_add_neg,←mul_neg,
      Int.add_mul_ediv_left _ _ W]
    rfl
  let e := Fintype.equivFinOfCardEq (α:=ZMod (p^(j+1))) (ZMod.card _)
  refine ⟨fun x => e (↑(L x.val)),?_⟩
  intro x _ y _ V
  have Z := e.injective V.symm
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow] at Z
  have X := (T.shift s).follows B.shift x x.2 y y.2 (j+1) J Z
  refine ⟨X,?_⟩
  have W := dvd_add Z (dvd_mul_of_dvd_right X (s.val:ℤ))
  rw [E,E,sub_sub_sub_comm,←mul_sub,sub_add_cancel] at W
  exact W

/-- Below the cut, the forbidden direction only has to be absent between
different classes. Within a class, compatible differences give the other bounds. -/
theorem between (H : Feasible p (d+k) (d+k+(g+h)+1) z) (M : 0 < d+k)
    (R : U ⊆ range (p^d)) (T : Together p g z (tiles p d k U))
    (F : coherent p d k g z U) (B : Avoid d g z s (tiles p d k U))
    (K : h+1 ≤ k+c) :
    (p+d*(p-1))*U.card ≤ (p+2+c*(p-1))*p^d := by
  have X : ∀ i j : ↥(tiles p d k U), i ≠ j →
      ¬ (p:ℤ)^(d+k) ∣ (patch p g z j).1-(patch p g z i).1 := by
    intro i j I D
    apply I
    change (p:ℤ)^(d+k) ∣ (j.val:ℤ)-i.val at D
    rw [←Int.natCast_pow,←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at D
    exact Subtype.ext (D.eq_of_lt_of_lt (tiles.mem.mp i.2).1 (tiles.mem.mp j.2).1)
  apply density (prime p) M (T.rectangle H tiles.sub) X (shadow T B)
    (F.late (prime p).pos T) _ K
  rw [card_univ,Fintype.card_coe,tiles.card (prime p).pos R]

#print axioms between
end Torus.Chain.Canopy.Energy
