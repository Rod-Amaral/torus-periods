import TorusFiveArborStretchAmend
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

theorem weak_pair (odd:2<p) (ha:0<a) (H:Feasible p (a+1) (a+(d+1)+2) z)
    (Q:Common p a d z) (R:Apart p a d z) (N:x≠y)
    (I:¬FixedClass p a (a+(d+1)) z x.val)
    (V:amend p a d z∈clash p a d (Rows.graph p a z) x y):False:=by
  obtain ⟨j,J,E⟩:=order_below (distinct N)
  have L:=close V J E.1
  have K:=((old (b:=a+d) (Rows.graph p a z y) (amend p a d z y)).sub
    (old (Rows.graph p a z x) (amend p a d z x))).of_dvd
      (pow_dvd_pow _ (show j+d+1≤a+d by omega))
  have U:=K.dvd_iff.mp ((pow_dvd_pow _ (show j+d+1≤j+(d+1)+1 by omega)).trans L)
  simp only [Rows.graph,Tree.pt,←mul_sub,pow_succ',
    Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)] at U
  have B:=weak (x:=x) (y:=y) odd H Q R I J E U
  have M:¬FixedClass p a (a+(d+1)) z y.val:=by
    intro W
    exact (((lastClass y.isLt).mp W).fast odd H y.isLt x.isLt).symm j J E
      ((pow_dvd_pow _ (show j+(d+1)≤a+d by omega)).trans B.2)
  have T:=different ha N I M B.1
  have P:(Rows.graph p a z x).2≡(Rows.graph p a z y).2 [ZMOD (p:ℤ)^(a+d+1)]:=by
    rw [Int.modEq_iff_dvd,pow_succ']
    simp only [Rows.graph,Tree.pt,←mul_sub]
    exact mul_dvd_mul_left _ B.2
  have G:=(inside (g:=Rows.graph p a z) (i:=x) (j:=y) (d:=d) ha B.1).mp V
  have W:=((higher (b:=a+d) (P.of_dvd (pow_dvd_pow _ (Nat.le_succ _))) _ _).mp G)
  have D:((Rows.graph p a z x).2-(Rows.graph p a z y).2)/(p:ℤ)^(a+d)≡0 [ZMOD p]:=by
    have H₀:=Int.modEq_iff_dvd.mp P.symm
    rw [pow_succ] at H₀
    obtain ⟨t,W⟩:=H₀
    rw [W,mul_assoc,Int.mul_ediv_cancel_left _ (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))]
    exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_zero] at D
  exact T (sub_eq_zero.mp (W.trans D)).symm

theorem all_pairs (odd:2<p) (ha:0<a) (H:Feasible p (a+1) (a+(d+1)+2) z)
    (Q:Common p a d z) (R:Apart p a d z):
    Avoids (pairs p a d (Rows.graph p a z)) (amend p a d z):=by
  apply avoidsPairs.mpr
  intro i j ij
  by_cases I:FixedClass p a (a+(d+1)) z i.val
  · by_cases J:FixedClass p a (a+(d+1)) z j.val
    · have U (A:Point):add p (a+d) A 0=A:=by simp [add]
      dsimp only
      rw [unchanged I,unchanged J,U,U]
      exact (fast ij).mpr (((lastClass i.isLt).mp I).fast odd H i.isLt j.isLt)
    exact Gap.symm (Classical.byContradiction (weak_pair odd ha H Q R ij.symm J))
  exact Classical.byContradiction (weak_pair odd ha H Q R ij I)

#print axioms weak_pair
#print axioms all_pairs

end Stretch

end Column

end Repair

end Torus.Compression
