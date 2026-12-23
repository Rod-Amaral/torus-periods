import TorusFiveArborStretchNine
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Column
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
variable {x y o:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {ρ:Fin (p^a)→Fin (p^k)} {φ:Fin (p^a)→ZMod p}

namespace Stretch
open Torus.Pencil.Arbor.Depth.Orders
variable {x₀ y₀ v₁:ℕ}

/-- Any low line occurs entirely in groups where the next digit must be left alone. -/
theorem avoids (odd:2<p) (H:Feasible p (a+1) (a+(d+1)+2) z)
    (Q:Common p a d z) (R:Apart p a d z) (F:Few p a d z)
    (Z:∀x:Fin (p^a),FixedClass p a (a+(d+1)) z x.val → φ x=0):
    Avoids (lines 1 1 p a (a+d) (Rows.graph p a z)) φ:=by
  rw [avoidsLines]
  intro x y o ij il jl _ L
  have B:=drop L
  have I:=forced odd H Q R F ij il jl B
  have J:=forced odd H Q R F jl ij.symm il.symm (rotateLine B)
  have K:=forced odd H Q R F il.symm jl.symm ij (rotateLine (rotateLine B))
  have U (A:Point):add p (a+d) A 0=A:=by simp [add]
  rw [Z _ I,Z _ J,Z _ K,U,U,U,add_assoc] at L
  have M {b:ℕ} (T:b<p^a):= ((lastClass x.isLt).mp I).fast odd H x.isLt T
  rcases farOr p a (Rows.graph p a z x) (Rows.graph p a z y) (Rows.graph p a z o)
    with ⟨_,_,E⟩|⟨_,_,E⟩|⟨P,_⟩
  · exact M y.isLt _ E.1 E.2.1 (span H I J K ij il jl L E)
  · exact M o.isLt _ E.1 E.2.1 (span H I K J il ij jl.symm (swap L) E)
  exact distinct ij P

/-- At each weak group insert its last input digit. -/
noncomputable def amend (p a d:ℕ) (z:ℕ→ℤ) (x:Fin (p^a)):ZMod p:=
  if FixedClass p a (a+(d+1)) z x.val then 0 else ↑(x.val/p^(a-1))

theorem unchanged (V:FixedClass p a (a+(d+1)) z x.val):amend p a d z x=0:=
  ite_eq_left V

theorem different (ha:0<a) (N:x≠y)
    (I:¬FixedClass p a (a+(d+1)) z x.val)
    (J:¬FixedClass p a (a+(d+1)) z y.val)
    (K:(p:ℤ)^(a-1)∣(y.val:ℤ)-x.val):amend p a d z x≠amend p a d z y:=by
  intro L
  rw [amend,amend,ite_eq_right I,ite_eq_right J,ZMod.natCast_eq_natCast_iff] at L
  have C:a=a-1+1:=by omega
  have Z (u:Fin (p^a)):u.val/p^(a-1)<p:=quotient (by rw [←C];exact u.isLt)
  have P:=Nat.mod_add_div x.val (p^(a-1))
  rw [show x.val%p^(a-1)=y.val%p^(a-1) from mod_nat.mp K,
    L.eq_of_lt_of_lt (Z x) (Z y),Nat.mod_add_div] at P
  exact N (Fin.ext P.symm)

#print axioms avoids
#print axioms different

end Stretch

end Column

end Repair

end Torus.Compression
