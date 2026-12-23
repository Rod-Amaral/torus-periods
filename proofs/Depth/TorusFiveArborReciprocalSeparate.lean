import TorusFiveArborReciprocalTrace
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

theorem unique_hit (H:Free p b n z) (X:x<p^b) (R:(q:F)≠0)
    (Y:y<p^b) (V:v<p^b) (E:partner p b d q z x y) (D:partner p b d q z x v):y=v:=by
  have K:=Torus.Pencil.unique (d:=d) H X R
  rw [←card_filter] at K
  exact card_le_one.mp K y (mem_filter.mpr ⟨mem_range.mpr Y,E⟩)
    v (mem_filter.mpr ⟨mem_range.mpr V,D⟩)

theorem no_overlap (H:Free p (j+h) n z) (B:Block p j h σ z g)
    (J:0<j) (N:0<h) (R:(q:F)≠0) (X:x<p^h) (Y:y<p^h) (W:w<p^(j+h))
    (E:Exact p 0 ((w:ℤ)-σ x)) (M:Meets p d q z (σ x) w h):
    ¬partner p h d q g x y:=by
  intro K
  obtain ⟨t,_,C,V⟩:=Sector.extend E (one_digit rfl (BranchRay.trim M N)) (by omega:0<j+h)
  have D:=(Sector.precise E M (BranchRay.trim V (by omega)))
  have P:=B.change X Y K D
  have A:partner p (j+h) d t z (σ x) w:=⟨by rintro rfl;exact E.2 (by simp),V⟩
  have L:=unique_hit H (B.bound x X) (C.trans_ne R) (B.bound y Y) W P A
  subst w
  apply E.2
  rw [B.dx _ X _ Y]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ J) _

theorem Block.at_most (H:Free p (j+(a+1)) n z)
    (B:Block p j (a+1) σ z g) (X:x<p^(a+1)) (R:(q:F)≠0):
    (∑y∈range (p^(a+1)),if partner p (a+1) d q g x y then 1 else 0:ℕ)≤1:=by
  rw [←card_filter]
  apply card_le_one.mpr
  intro y Y v V
  obtain ⟨Y₁,Y₂⟩:=mem_filter.mp Y
  obtain ⟨V₁,V₂⟩:=mem_filter.mp V
  have I:=mem_range.mp Y₁
  have J:=mem_range.mp V₁
  have E:σ y=σ v:=unique_hit H (B.bound x X) R (B.bound y I) (B.bound v J)
    (B.change X I Y₂ (by simp)) (B.change X J V₂ (by simp))
  have U:=B.dx y I v J
  rw [E,sub_self] at U
  have P:=(mul_eq_zero.mp U.symm).resolve_left
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))
  exact Nat.cast_injective (sub_eq_zero.mp P).symm

end Torus.Pencil.Arbor.Depth.Reciprocal
