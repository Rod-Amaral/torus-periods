import TorusFiveArborEnergyWall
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

theorem span (B : ∀ r ∈ U, starts p d k g z r) (T : Together p g z U) :
    Together p g z (tiles p d k U) := by
  intro x X y Y
  obtain ⟨A,R⟩ := tiles.mem.mp X
  obtain ⟨L,J⟩ := tiles.mem.mp Y
  have K := pow_dvd_pow (p:ℤ) (Nat.le_add_left g d)
  have V := dvd_sub (dvd_add (K.trans ((B _ J).compare L)) (T _ R _ J))
    (K.trans ((B _ R).compare A))
  convert V using 1
  ring

omit [Fact p.Prime] in
theorem inside (B : ∀ r ∈ U, starts p d k g z r) : coherent p d k g z U := by
  intro x X y Y j J G
  obtain ⟨A,R⟩ := tiles.mem.mp X
  rw [add_comm g]
  exact (B _ R).1 _ A (same_residue _) _ (tiles.mem.mp Y).1 _ J G

theorem fixed (O : 2<p) (H : Feasible p (d+(a+1)) (2*(d+(a+1))+c) z)
    (R : U ⊆ range (p^d)) (B : ∀ r ∈ U, starts p d (a+1) (d+j) z r)
    (T : Together p (d+j) z U) (J : j ≤ c) :
    (p+d*(p-1))*U.card ≤ (p+2+(c-j)*(p-1))*p^d := by
  rw [show 2*(d+(a+1))+c = d+(a+1)+(d+j+(a+(c-j)))+1 by omega] at H
  exact between H (by omega) R (span B T) (inside B) (exclusion O H B) (by omega)

theorem refine_color (T : Together p t z U) (b : ℕ) :
    ∃ V ⊆ U, U.card ≤ p^b*V.card ∧ Together p (t+b) z V := by
  induction b with
  | zero => exact ⟨U,Subset.rfl,by simp,T⟩
  | succ b ih =>
    obtain ⟨V,L,Q,F⟩ := ih
    rcases V.eq_empty_or_nonempty with D|N
    · subst V
      exact ⟨∅,empty_subset _,by simpa using Q,fun _ X => (notMem_empty _ X).elim⟩
    obtain ⟨W,A,B,C⟩ := F.next N
    exact ⟨W,A.trans L,Q.trans (by rw [pow_succ,mul_assoc];exact Nat.mul_le_mul_left _ B),C⟩

theorem one_gain (O : 2<p) (H : Feasible p (d+(a+1)) (2*(d+(a+1))+c) z)
    (R : U ⊆ range (p^d)) (B : ∀ r ∈ U, starts p d (a+1) (d+j) z r)
    (T : Together p t z U) (M : t ≤ d) (J : j ≤ c) :
    (p+d*(p-1))*U.card ≤ p^j*(p+2+(c-j)*(p-1))*(p^(d-t)*p^d) := by
  obtain ⟨V,L,Q,F⟩ := refine_color T (j+(d-t))
  rw [show t+(j+(d-t))=d+j by omega] at F
  have Z := fixed O H (L.trans R) (fun _ A => B _ (L A)) F J
  calc
    _ ≤ _ := Nat.mul_le_mul_left (p+d*(p-1)) Q
    _ = p^(j+(d-t))*((p+d*(p-1))*V.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ Z
    _ = _ := by rw [pow_add];ring

#print axioms one_gain
end Torus.Chain.Canopy.Energy
