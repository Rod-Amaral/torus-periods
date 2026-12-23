import TorusFiveArborReserveNeed
namespace Torus.Pencil.Arbor.Depth.Reserve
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
open Torus.Pencil.Arbor.Depth.Lens

theorem unused (L:Lip 3 z) (G:Gain m D z f A) (S:Solid 3 m f A)
    (J:d<D) (R:r≠0) (X:x<3^m):load m d r z x=0:=by
  apply sum_eq_zero
  intro y Y
  apply sum_eq_zero
  intro j U
  apply ite_eq_right
  rintro ⟨E,M⟩
  have P:=through L G X (mem_range.mp Y) (S _ X) (S _ (mem_range.mp Y))
    (mem_range.mp U) E.1
  have K:fits 3 (j+1) d 0 ((y:ℤ)-x) (z y-z x):=by
    simp only [fits,Nat.cast_zero,mul_zero,zero_mul,Int.modEq_iff_dvd,zero_sub,dvd_neg]
    exact (pow_dvd_pow _ (by omega:j+1+d≤j+D)).trans P
  have :=match_res (Nat.lt_succ_self j) E M K
  exact R (by simpa using this.symm)

theorem reserve (L:Lip 3 z) (G:Gain m D z f A) (S:Solid 3 m f A) (b x:ℕ):
    waste 3 m (b+D) z x=spare m b D z x:=by
  let J (u:ℕ×F):ℕ×F:=(u.1+D,u.2)
  have incl:(Torus.Tree.Allowed 3 (b+1)).image J ⊆ Torus.Tree.Allowed 3 (b+D+1):=by
    intro w W
    obtain ⟨⟨d,r⟩,V,rfl⟩:=mem_image.mp W
    obtain ⟨P,Q⟩:=allowed_iff.mp V
    apply allowed_iff.mpr
    exact ⟨by omega,Q.imp_right (by omega)⟩
  have inj:Function.Injective J:=by rintro ⟨d,r⟩ ⟨e,s⟩ eq;simpa [J] using eq
  unfold waste spare
  symm
  have K:=sum_image (f:=fun w:ℕ×F=>gap m w.1 w.2 z x) (s:=Torus.Tree.Allowed 3 (b+1)) inj.injOn
  apply K.symm.trans
  apply sum_subset incl
  rintro ⟨d,r⟩ W V
  obtain ⟨P,Q⟩:=allowed_iff.mp W
  have B₁:d<D:=by
    by_contra! R
    apply V
    refine mem_image.mpr ⟨(d-D,r),allowed_iff.mpr ⟨by omega,Q.imp_right (by omega)⟩,?_⟩
    simp [J,Nat.sub_add_cancel R]
  have R:r≠0:=Q.resolve_right (by omega)
  apply Nat.eq_zero_of_le_zero
  exact gap_le (fun y Y _=>by rw [unused L G S B₁ R Y];exact Nat.zero_le _)
end Torus.Pencil.Arbor.Depth.Reserve
