import TorusFiveArborJumpBase
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

namespace Jump
open Torus.Chain.Divide Torus.RowGraph
variable {q C h D:ℕ} {I J:ZMod p} {w:ℕ→ℤ}

def Dilated (p m:ℕ) (z w:ℕ→ℤ):Prop:=
  ∀x<p^m,∀y<p^m,z y-z x=(p:ℤ)*(w y-w x)

theorem Dilated.sub (D:Dilated p (m+1) z w) (L:Lip p z) (W:Lip p w) (i:ZMod p):
    Dilated p m (child z i) (child w i):=by
  intro x X y Y
  have K:=D _ (put_lt i X) _ (put_lt i Y)
  rw [dy L,dy W] at K
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (prime p).ne_zero) K

theorem Dilated.deep (R:Dilated p m z w) (d:ℕ):
    Deep p 0 m (d+1) z ↔ Deep p 0 m d w:=by
  have K (x:ℕ) (X:x<p^m) (y:ℕ) (Y:y<p^m) (j:ℕ):
      (p:ℤ)^(j+(d+1))∣z y-z x ↔ (p:ℤ)^(j+d)∣w y-w x:=by
    rw [R x X y Y,←Nat.add_assoc,pow_succ',
      Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)]
  exact ⟨fun U x X y Y j J B=>(K x X y Y j).mp (U x X y Y j J B),
    fun U x X y Y j J B=>(K x X y Y j).mpr (U x X y Y j J B)⟩

theorem Dilated.rise (D:Dilated p (m+2) z w) (L:Lip p z) (W:Lip p w) (i:ZMod p):
    Rise p m z i ↔ Rise p m w i:=by
  constructor
  · rintro ⟨d,N,E⟩
    cases d with
    | zero=>exact (N (bottom L _)).elim
    | succ d=>exact ⟨d,fun V=>N ((D.deep d).mpr V),((D.sub L W i).deep d).mp E⟩
  rintro ⟨d,N,E⟩
  exact ⟨d+1,fun V=>N ((D.deep d).mp V),((D.sub L W i).deep d).mpr E⟩

theorem Dilated.same (D:Dilated p (m+1) z w) (L:Lip p z) (W:Lip p w) (x:ℕ):
    steps p m z x=steps p m w x:=by
  induction m generalizing z w x with
  | zero=>rfl
  | succ m ih=>
    simp only [steps]
    rw [ih (D.sub L W (x:ZMod p)) (L.sub _) (W.sub _)]
    simp only [D.rise L W]

theorem same_cut (L:Lip p z) (Q:Quiet p (m+1) z) (x:ℕ):
    steps p m z x=steps p m (Torus.Tree.cut p (m+1) z) x:=by
  have D:Dilated p (m+1) z (Torus.Tree.cut p (m+1) z):=
    fun _ X _ Y=>cut_diff L Q X Y
  exact D.same L (cut_lip L Q) x

end Jump

end Torus.Chain.Canopy
