import TorusFiveArborReciprocalRays
namespace Torus.Pencil.Arbor.Depth.Reciprocal
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}

omit [Fact p.Prime] in
theorem scale_fit {X Y:ℤ} (K:fits p h d q X Y):
    fits p (j+h) d q ((p:ℤ)^j*X) ((p:ℤ)^j*Y):=by
  unfold fits at K ⊢
  rw [Nat.add_assoc,pow_add _ j,mul_left_comm ((p:ℤ)^d*q)]
  exact K.mul_left'

structure Block (p j h:ℕ) (σ:ℕ→ℕ) (z g:ℕ→ℤ):Prop where
  bound:∀x<p^h,σ x<p^(j+h)
  dx:∀x<p^h,∀y<p^h,(σ y:ℤ)-σ x=(p:ℤ)^j*((y:ℤ)-x)
  dy:∀x<p^h,∀y<p^h,z (σ y)-z (σ x)=(p:ℤ)^j*(g y-g x)

theorem Block.change (B:Block p j h σ z g) (X:x<p^h) (Y:y<p^h)
    (K:partner p h d q g x y) (D:(p:ℤ)^h∣(w:ℤ)-q):
    partner p (j+h) d w z (σ x) (σ y):=by
  have E:=B.dx x X y Y
  constructor
  · intro I
    rw [I,sub_self] at E
    have :=(mul_eq_zero.mp E.symm).resolve_left
      (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))
    exact K.1 (Nat.cast_injective (sub_eq_zero.mp this).symm)
  apply change_slope (j:=j) (E.symm ▸ dvd_mul_right _ ((y:ℤ)-x)) _ D
  rw [E,B.dy _ X _ Y]
  exact scale_fit K.2

omit [Fact p.Prime] in
theorem Block.same (p h:ℕ) (z:ℕ→ℤ):Block p 0 h id z z:=by
  constructor <;> simp

theorem Block.prepend (B:Block p j h σ (child z i) g) (L:Lip p z):
    Block p (j+1) h (put i ∘ σ) z g:=by
  constructor
  · intro x X
    rw [show j+1+h=j+h+1 by omega]
    exact put_lt i (B.bound x X)
  · intro x X y Y
    simp only [Function.comp_apply,Tree.dx,B.dx _ X _ Y,pow_succ',mul_assoc]
  intro x X y Y
  simp only [Function.comp_apply,Tree.dy L,B.dy _ X _ Y,pow_succ',mul_assoc]

end Torus.Pencil.Arbor.Depth.Reciprocal
