import TorusFiveSpinVertical
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.Strips Torus.Stack
variable {a b c d q n:ℕ} {I:Type} [Fintype I] {G:I→Point}
variable {i j:I} {A B:ZMod p→I}

theorem stationary (hc:c.Prime) (odd:2<c) (small:c^k<p) (sz:threshold (2*c)≤p)
    (h:Uniform (c*p) (c^(k+1)*p^2) G) (cp:(c*c^(k+1)).Coprime (p*p^2))
    (eq:col c (G i)=col c (G j)) (l:low p (G i)=low p (G j)) :
    low c (G i)=low c (G j) := by
  by_contra v
  have large:2<p:=by nlinarith [(threshold_simple (by omega:0<2*c)).trans sz]
  obtain ⟨Q,u⟩:=array_on hc sz h cp (across hc large h cp eq l v)
  exact small.not_ge (u.minimum hc odd h cp)

theorem low_stable (hc:c.Prime) (ha:0<a) (odd:2<c) (small:c^k<p) (sz:threshold (2*c)≤p)
    (h:Uniform (a*c*p) (b*c^(k+1)*p^2) G) (cp:(a*c*(b*c^(k+1))).Coprime (p*p^2))
    (co:(a*b).Coprime (c*c^(k+1))) (eq:col (a*c) (G i)=col (a*c) (G j))
    (l:low p (G i)=low p (G j)) :
    low c (G i)=low c (G j) := by
  rw [mul_mul_mul_comm] at cp
  have v:=cp.of_dvd_left (dvd_mul_left _ _)
  have w:=cp.of_dvd_left (dvd_mul_right _ _)
  have t:(c*p*(c^(k+1)*p^2)).Coprime (a*b):=by
    rw [mul_mul_mul_comm];exact co.symm.mul_left w.symm
  have H:=h.flip
  rw [mul_right_comm c a p,mul_right_comm (c^(k+1)) b (p^2)] at H
  have x:=(ZMod.intCast_eq_intCast_iff _ _ _).mp eq
  rw [Nat.cast_mul] at x
  let z:=col a (G j)
  let r:portion G z:=⟨i,part.mpr ((ZMod.intCast_eq_intCast_iff _ _ _).mpr (x.of_mul_right _))⟩
  let s:portion G z:=⟨j,part.mpr rfl⟩
  exact stationary hc odd small sz (H.slice t (Nat.mul_pos hc.pos (Tree.prime p).pos) ha z) v
    (i:=r) (j:=s) ((ZMod.intCast_eq_intCast_iff _ _ _).mpr (x.of_mul_left _)) l

#print axioms low_stable

end
end Torus.Mirror.Spin
