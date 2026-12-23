import TorusFiveArborJumpFormula
import TorusFiveArborLocalTail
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

theorem put_same (i:ZMod p) (a x y:ℕ):
    put i x≡put i y [MOD p^(a+1)] ↔ x≡y [MOD p^a]:=by
  rw [Nat.modEq_iff_dvd,Nat.modEq_iff_dvd,Nat.cast_pow,Nat.cast_pow,dx,pow_succ',
    Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)]

theorem put_first (E:put I x≡put J y [MOD p^(a+1)]):I=J:=by
  have B:=E.of_dvd (dvd_pow_self p (Nat.succ_ne_zero a))
  simpa only [put_cast] using (ZMod.natCast_eq_natCast_iff _ _ p).mpr B

theorem at_child (L:Lip p z) (i:ZMod p):
    DeepAt p (a+1) (m+1) d z (put i x) ↔ DeepAt p a m d (child z i) x:=by
  have K (u v j:ℕ):
      (p:ℤ)^(j+1+d)∣z (put i v)-z (put i u) ↔ (p:ℤ)^(j+d)∣child z i v-child z i u:=by
    rw [dy L,show j+1+d=j+d+1 by omega,pow_succ',
      Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)]
  constructor
  · intro E u U A v V j J G
    apply (K u v j).mp
    apply E _ (put_lt i U) ((put_same _ _ _ _).mpr A) _ (put_lt i V) _ (by omega)
    rw [dx,pow_succ']
    exact mul_dvd_mul_left _ G
  intro E u U A v V j J G
  obtain ⟨l,y,Y,rfl⟩:=breakdown U
  obtain ⟨r,w,W,rfl⟩:=breakdown V
  have R:=put_first A
  subst l
  obtain ⟨h,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  have B:put i y≡put r w [MOD p^(h+1)]:=Nat.modEq_iff_dvd.mpr (by rw [Nat.cast_pow];exact G)
  have D:=put_first B
  subst r
  apply (K y w h).mpr
  apply E _ Y ((put_same _ _ _ _).mp A) _ W _ (by omega)
  have T:=Nat.modEq_iff_dvd.mp ((put_same _ _ _ _).mp B)
  rwa [Nat.cast_pow] at T

end Jump

end Torus.Chain.Canopy
