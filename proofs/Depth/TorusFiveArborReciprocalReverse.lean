import TorusFiveArborReciprocalRestrict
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

theorem mirror (T:Tint p (j+(a+1)) d z f)
    (S:Solid p (j+a) (f ∘ put i) v₁) (I:i≠l) (K:v₂-v₁=r*(l-i))
    (H:Feasible p (j+(a+1)) n z) (R:r≠0) (J:0<j)
    (X:x<p^(j+(a+1))) (Y:y<p^(j+(a+1))) (C:(x:F)=i)
    (E:Exact p j ((y:ℤ)-x)) (A:matchAt p d j r ((y:ℤ)-x) (z y-z x))
    (P:∀w<p^(j+a),f (put l w)=v₁ ∨ f (put l w)=v₂):
    ∃k<p^a,∀w<p^(j+a),w≡k [MOD p^a]→f (put l w)=v₁:=by
  have W:=single T S I K H R J X Y C E.1
  rw [wt_exact _ _ (by omega:j<j+(a+1)) E,ite_eq_left A] at W
  have D:0<(emptyClasses (j+a) a l f v₂).card:=
    Nat.pos_of_mul_pos_left ((Nat.pow_pos (prime p).pos).trans_le W)
  obtain ⟨k,Q⟩:=card_pos.mp D
  obtain ⟨U,V⟩:=mem_filter.mp Q
  exact ⟨_,mem_range.mp U,fun w W L=>(P w W).resolve_right (V _ W L)⟩

theorem nine729 {i l r u v:ZMod 3} {f:ℕ→ZMod 3}
    (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (S:Solid 3 5 (f ∘ put i) u)
    (I:i≠l) (K:v-u=r*(l-i)) (R:r≠0) (X:x<729) (Y:y<729) (C:(x:ZMod 3)=i)
    (E:Exact 3 4 ((y:ℤ)-x)) (A:matchAt 3 5 4 r ((y:ℤ)-x) (z y-z x))
    (P:∀w<243,f (put l w)=u ∨ f (put l w)=v):
    ∃k<3,∀w<243,w≡k [MOD 3]→f (put l w)=u:=
  mirror (a:=1) (j:=4) T S I K H R (by decide) X Y C E A P

theorem twentyseven729 {i l r u v:ZMod 3} {f:ℕ→ZMod 3}
    (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (S:Solid 3 5 (f ∘ put i) u)
    (I:i≠l) (K:v-u=r*(l-i)) (R:r≠0) (X:x<729) (Y:y<729) (C:(x:ZMod 3)=i)
    (E:Exact 3 3 ((y:ℤ)-x)) (A:matchAt 3 5 3 r ((y:ℤ)-x) (z y-z x))
    (P:∀w<243,f (put l w)=u ∨ f (put l w)=v):
    ∃k<9,∀w<243,w≡k [MOD 9]→f (put l w)=u:=
  mirror (a:=2) (j:=3) T S I K H R (by decide) X Y C E A P

end Torus.Pencil.Arbor.Depth.Reciprocal
