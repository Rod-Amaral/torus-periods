import TorusFiveArborLensAdjacent
namespace Torus.Pencil.Arbor.Depth.Lens
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}

def Wide (m d q s:ℕ) (z:ℕ→ℤ) (x:ℕ):Prop:=
  ∀v:ℕ,(3:ℤ)^s∣(v:ℤ)-x→(3:ℤ)^(s+1+d)∣z v-z x→Bound 3 m d q (s+1) z v

theorem Wide.down (K:Wide (m+1) d q s z (put i x)) (H:Lip 3 z):
    Wide m d q s (child z i) x:=by
  intro v P Q
  apply Bound.down H
  apply K
  · rw [dx];exact dvd_mul_of_dvd_right P _
  rw [dy H];exact dvd_mul_of_dvd_right Q _

theorem anchor_wide (H:Feasible 3 (m+1) n z) (W:w<3^(m+1))
    (E:Exact 3 0 ((put i x:ℤ)-w))
    (R:(q:F)≠0) (V:fits 3 (m+1) d q ((put i x:ℤ)-w) (z (put i x)-z w))
    (J:s+1≤m):
    Wide m d q s (child z i) x:=by
  intro v P Q
  have B:(↑(3:ℕ):ℤ)^(s+1)∣(put i v:ℤ)-put i x:=by
    rw [dx,pow_succ'];exact mul_dvd_mul_left _ P
  have I:fits 3 (s+1) d q ((put i v:ℤ)-put i x) (z (put i v)-z (put i x)):=by
    rw [fits,Int.modEq_iff_dvd,add_comm (s+1) d,pow_add,dvd_sub_left]
    · rw [mul_assoc];exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right B _)
    rw [dy H.lip,←pow_add,add_comm d];exact dvd_mul_of_dvd_right Q _
  have K:fits 3 (s+1) d q ((put i v:ℤ)-w) (z (put i v)-z w):=by
    simpa only [fits,←mul_add,sub_add_sub_cancel] using
      Int.ModEq.add I (trim V (by omega:s+1≤m+1))
  have A₁:Exact 3 0 ((put i v:ℤ)-w):=by
    refine ⟨by simp,fun N=>E.2 ?_⟩
    have :=dvd_sub N ((pow_dvd_pow _ (by omega:0+1≤s+1)).trans B)
    rwa [sub_sub_sub_cancel_left] at this
  obtain ⟨u,_,U,F₁⟩:=extend A₁ (one_digit rfl (trim K (by omega)))
    (Nat.zero_lt_succ m)
  have L:=precise A₁ K (trim F₁ (by omega))
  apply Bound.step H.lip
  intro j J₁ P₁ S V₁ Q₁
  apply exterior_bound H.free W A₁ (show (u:F)≠0 by rw [U];exact R) F₁ J₁ P₁
    (by omega) V₁
  exact fun y Y=>⟨(Q₁ y Y).1,change_slope (Q₁ y Y).1 (Q₁ y Y).2 L⟩
end Torus.Pencil.Arbor.Depth.Lens
