import TorusFiveArborRepair729
import TorusFiveArborOrderClasses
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

def Common (p a d:ℕ) (z:ℕ→ℤ):Prop:=
  ∀i<p^a,FixedClass p a (a+d) z i

theorem fixed_iff (I:x₀<p^a) (B:Peaks.Within p 0 0 a z w x₀):
    FixedClass p a (a+d) z x₀ ↔ Torus.Pencil.Prefix p 1 d w:=by
  constructor
  · intro E i hi j hj
    have H (t:ℕ) (ht:t<p^1):(p:ℤ)^(a+d)∣z (x₀+p^a*t)-z x₀:=
      E _ (Rows.below ⟨_,I⟩ ⟨_,ht⟩) (same ⟨_,I⟩ ⟨_,ht⟩)
    have Q:=dvd_sub (H j hj) (H i hi)
    rw [sub_sub_sub_cancel_right,B.2 i hi j hj,zero_add,pow_add _ a d,
      Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))] at Q
    simpa using Q
  intro P t ht M
  obtain ⟨u,rfl⟩:=covers (p:=p) (k:=1) ⟨_,I⟩ _ ht M
  have K:=B.2 0 (Nat.pow_pos (prime p).pos) u.val u.isLt
  simp only [mul_zero,add_zero,zero_add] at K
  rw [index,K,pow_add]
  exact mul_dvd_mul_left _ (P 0 (Nat.pow_pos (prime p).pos) _ u.isLt)

theorem exposed (odd:2<p) (H:Feasible p (a+1) n z) (I:x₀<p^a)
    (Q:FixedClass p a (a+d) z x₀) (N:¬FixedClass p a (a+(d+1)) z x₀):
    Clear p a d a z x₀:=by
  have K:=H.high_odd odd
  obtain ⟨h,rfl⟩:=Nat.exists_eq_add_of_le' (show a≤n by omega)
  obtain ⟨w,W,E⟩:=sectionGraph (a:=0) H I
  have P:=localStart E W ((fixed_iff I E).mp Q) (mt (fixed_iff I E).mpr N)
  exact (P.final odd H).2.1

#print axioms exposed

end Stretch

end Column

end Repair

end Torus.Compression
