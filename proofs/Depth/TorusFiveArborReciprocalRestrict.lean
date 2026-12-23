import TorusFiveArborReciprocalEmpty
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
variable {f:ℕ→ZMod p} {v₁ v₂:ZMod p}

theorem scale_weight (B:Block p j h σ z g) (X:x<p^h) (Y:y<p^h) (r:F) (d:ℕ):
    wt (j+h) d r ((σ y:ℤ)-σ x) (z (σ y)-z (σ x)) =
      p^j*wt h d r ((y:ℤ)-x) (g y-g x):=by
  rw [B.dx _ X _ Y,B.dy _ X _ Y]
  clear B
  induction j with
  | zero=>simp
  | succ j ih=>
    rw [show j+1+h=j+h+1 by omega,pow_succ',pow_succ' p,mul_assoc,mul_assoc,
      wt_step,ih,mul_assoc]

theorem restrict_pair (L:Lip p z) (X:x<p^(j+h)) (Y:y<p^(j+h))
    (E:(p:ℤ)^j∣(y:ℤ)-x):
    ∃σ:ℕ→ℕ,∃g:ℕ→ℤ,Block p j h σ z g ∧
      ∃u<p^h,∃v<p^h,σ u=x ∧ σ v=y:=by
  induction j generalizing z x y with
  | zero=>
    rw [zero_add] at X Y
    exact ⟨_,_,Block.same p h z,x,X,y,Y,rfl,rfl⟩
  | succ j ih=>
    rw [show j+1+h=j+h+1 by omega] at X Y
    obtain ⟨i,x,X₁,rfl⟩:=breakdown X
    obtain ⟨l,y,Y₁,rfl⟩:=breakdown Y
    have I:i=l:=by
      have W:=(pow_dvd_pow _ (show 1≤j+1 by omega)).trans E
      rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff] at W
      simpa only [Int.cast_natCast,put_cast] using W
    subst l
    rw [pow_succ',Tree.dx,Int.mul_dvd_mul_iff_left
      (Int.natCast_ne_zero.mpr (prime p).ne_zero)] at E
    obtain ⟨σ,g,B,u,U,v,V,rfl,rfl⟩:=ih (Lip.sub L i) X₁ Y₁ E
    exact ⟨_,_,B.prepend L,u,U,v,V,rfl,rfl⟩

theorem single (T:Tint p (j+(a+1)) d z f)
    (S:Solid p (j+a) (f ∘ put i) v₁) (I:i≠l) (K:v₂-v₁=r*(l-i))
    (H:Feasible p (j+(a+1)) n z) (R:r≠0) (J:0<j)
    (X:x<p^(j+(a+1))) (Y:y<p^(j+(a+1))) (C:(x:F)=i)
    (E:(p:ℤ)^j∣(y:ℤ)-x):
    wt (j+(a+1)) d r ((y:ℤ)-x) (z y-z x)≤
      p^j*(emptyClasses (j+a) a l f v₂).card:=by
  obtain ⟨σ,g,B,u,U,v,V,rfl,rfl⟩:=restrict_pair H.lip X Y E
  have P:=gaps T S I K H.free R B J U C
  rw [scale_weight B U V]
  exact Nat.mul_le_mul_left _ (le_trans (single_le_sum (f:=fun y:ℕ=>
    wt (a+1) d r ((y:ℤ)-u) (g y-g u)) (fun _ _=>Nat.zero_le _) (mem_range.mpr V)) P)

end Torus.Pencil.Arbor.Depth.Reciprocal
