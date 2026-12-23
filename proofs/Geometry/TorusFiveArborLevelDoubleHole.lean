import TorusFiveArborLevelLate
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

/-- This conclusion does not need a height bound or a live root. -/
theorem lateAny (odd:2<p) (H:Feasible p (a+1) (a+1+(b+1)) z)
    (single:¬Vacant p a b 2 z):Prefix p (a+1) a z:=by
  induction b generalizing z with
  | zero=>
    by_cases Q:Quiet p (a+1) z
    · exact (low_impossible odd (H.cut Q)).elim
    exact late odd H Q single
  | succ b ih=>
    by_cases Q:Quiet p (a+1) z
    · have R:=ih (H.cut Q) (fun v=>single (v.up H.lip Q))
      intro x hx y hy
      rw [cut_diff H.lip Q hx hy]
      exact dvd_mul_of_dvd_right (R x hx y hy) _
    exact late odd H Q single

/-- An independent obstruction for arbitrary levels even at the
    larger height budget h_m + D. -/
theorem doubleHole (odd:2<p) (H:Feasible p (a+1) (a+1+(b+1)) z)
    (multi:0<a) (le:D≤a) (N:s≠0) (L:Thin p a D s z)
    (tight:a+1+(b+1)≤heightIndex p (a+1)+D):Vacant p a b 2 z:=by
  by_contra v
  obtain ⟨x,hx,W⟩:=H.half multi ((lateAny odd H v).lower le) tight N
  exact W.not_gt (L x hx)

theorem noEarlyPair (odd:2<p) (H:Feasible p (a+1) (a+1+(b+1)) z)
    (low:¬Vacant p a b 2 z) (le:D≤a) (N:s≠0) (L:Thin p a D s z):
    ∀ x<p^(a+1),∀d<D+1,∀r:F,r≠0 → load (a+1) d r z x=0:=by
  induction D generalizing b z with
  | zero=>
    have Q:Quiet p (a+1) z:=by
      apply spare H.lip (limited H.free) N
      intro x hx
      have:=L x hx
      omega
    intro x hx d hd r R
    rw [show d=0 by omega]
    exact Q x hx r (mem_units.mpr R)
  | succ D ih=>
    have P:=(lateAny odd H low).lower le
    have Q:=prefix_quiet H.lip P (P.gap H.lip L)
    cases b with
    | zero=>exact (low_impossible odd (H.cut Q)).elim
    | succ b=>
      have R:=ih (H.cut Q) (fun v=>low (v.up H.lip Q)) (by omega) (L.shift H.lip Q)
      rintro x hx (_|d) hd r U
      · exact Q x hx r (mem_units.mpr U)
      rw [shift_load H.lip Q d r hx]
      exact R x hx d (by omega) r U

#print axioms lateAny
#print axioms doubleHole
#print axioms noEarlyPair

end Depth

end Torus.Pencil.Arbor
