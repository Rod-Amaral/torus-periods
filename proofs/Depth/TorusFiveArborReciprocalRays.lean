import TorusFiveArborFacetRange
namespace Torus.Pencil.Arbor.Depth.Reciprocal
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def Meets (p d q:ℕ) (z:ℕ→ℤ) (x y:ℕ) (h:ℕ):Prop :=
  fits p h d q ((y:ℤ)-x) (z y-z x)

omit [Fact p.Prime] in
theorem Meets.flip (H:Meets p d q z x y h):Meets p d q z y x h:=by
  unfold Meets fits at H ⊢
  simpa only [neg_sub,←mul_neg] using Int.ModEq.neg H

omit [Fact p.Prime] in
theorem Meets.trans (H:Meets p d q z x y h) (K:Meets p d q z y w h):
    Meets p d q z x w h:=by
  unfold Meets fits at H K ⊢
  simpa only [←mul_add,sub_add_sub_cancel] using Int.ModEq.add K H

theorem signal (K:Meets p d q z x y (j+1)) (R:(q:F)=r):
    matchAt p d j r ((y:ℤ)-x) (z y-z x) ∨ ¬(p:ℤ)^j∣(y:ℤ)-x:=by
  by_cases V:(p:ℤ)^j∣(y:ℤ)-x
  · have D:(p:ℤ)^1∣(r.val:ℤ)-q:=by
      rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
      simp [R]
    exact .inl (change_slope V K D)
  exact .inr V

omit [Fact p.Prime] in
theorem locate {X:ℤ} (D:¬(p:ℤ)^h∣X):∃j<h,Exact p j X:=by
  induction h with
  | zero=>simp at D
  | succ h ih=>
    by_cases J:(p:ℤ)^h∣X
    · exact ⟨h,by omega,J,D⟩
    obtain ⟨j,L,V⟩:=ih J
    exact ⟨j,by omega,V⟩

theorem occupied (K:Meets p d q z x y h) (R:(q:F)=r)
    (D:¬(p:ℤ)^h∣(y:ℤ)-x) (L:h≤a):
    0<wt a d r ((y:ℤ)-x) (z y-z x):=by
  obtain ⟨j,J,V⟩:=locate D
  have K₁:Meets p d q z x y (j+1):=BranchRay.trim K J
  rw [wt_exact _ _ (by omega:j<a) V,ite_eq_left ((signal K₁ R).resolve_right (not_not.mpr V.1))]
  exact Nat.pow_pos (prime p).pos

end Torus.Pencil.Arbor.Depth.Reciprocal
