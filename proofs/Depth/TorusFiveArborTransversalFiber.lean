import TorusFiveArborTransversalReduce
namespace Torus.Pencil.Arbor.Depth.Transversal
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Shear

def Closed (p m D:ℕ) (z:ℕ→ℤ) (U:Finset ℕ):Prop:=
  ∀x∈U,∀y<p^m,(p:ℤ)^D∣z y-z x→y∈U

theorem partner_even (S:U⊆range (p^(a+1))) (G:∀x∈U,Full p (a+1) b D z x)
    (H:Free p (a+1) (p^n) z) (J:n≤a+1+(b+D+1))
    (W:j≤b) (T:u<p^(a+1)) (R:(u:ZMod p)≠0 ∨ j=b)
    (K:∀x∈U,∀y<p^(a+1),partner p (a+1) (j+D) u z x y→y∈U):
    2∣U.card:=by
  apply handshaking (fun x y=>if partner p (a+1) (j+D) u z x y then 1 else 0)
  · intro x y
    simp only [symmetric (x:=x) (y:=y)]
  · intro x
    simp [partner]
  intro x X
  refine Eq.trans ?_ ((G x X).pairs H J (mem_range.mp (S X)) W T R)
  apply sum_subset S
  intro y Y V
  exact ite_eq_right (fun P=>V (K _ X _ (mem_range.mp Y) P))

theorem divide {X Z q₀:ℤ} (H:fits p m D t X Z)
    (E:Z=(p:ℤ)^D*q₀) :
    q₀≡(t:ℤ)*X [ZMOD (p^m:ℕ)]:=by
  rw [fits,E,add_comm m D,pow_add,mul_assoc] at H
  rw [Nat.cast_pow]
  exact Int.ModEq.mul_left_cancel' (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)) H

theorem pass {g:ℕ→ℤ} {c:ℤ} {l:ℕ}
    (Q:Closed p m D z U) (E:∀x∈U,∀y∈U,z y-z x=(p:ℤ)^D*(g y-g x))
    (X:x∈U) (Y:y<p^m) (Z:g x-c≡(t:ℤ)*((x:ℤ)-l) [ZMOD (p^m:ℕ)])
    (K:fits p m D t ((y:ℤ)-x) (z y-z x)):
    y∈U ∧ g y-c≡(t:ℤ)*((y:ℤ)-l) [ZMOD (p^m:ℕ)]:=by
  obtain ⟨v,V,_⟩:=solve K
  have B₁:=Q x X y Y ⟨v,V⟩
  refine ⟨B₁,?_⟩
  have L:=divide K (E x X y B₁)
  simpa only [←mul_add,sub_add_sub_cancel] using L.add Z
end Torus.Pencil.Arbor.Depth.Transversal
