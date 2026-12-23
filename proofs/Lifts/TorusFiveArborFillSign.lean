import TorusFiveArborFillRows
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}

namespace Triangle
open Polynomial
noncomputable section
variable [Fact p.Prime] {h:ℕ} {S:Finset (ZMod p)} {z:ZMod p}
local notation "F" => ZMod p


def nz (p:ℕ) [Fact p.Prime] := (univ:Finset (ZMod p)).erase 0

theorem nz_card (p:ℕ) [Fact p.Prime] : (nz p).card=p-1:=by
  simp [nz,ZMod.card]

theorem signs (H:p=2*h+1) (Z:z≠0) : z^h=1 ∨ z^h=(-1:F) :=by
  apply sq_eq_one_iff.mp
  rw [←pow_mul,show h*2=p-1 by omega,ZMod.pow_card_sub_one_eq_one Z]

theorem few (L:0<h) (z:F) : ((nz p).filter fun r=>r^h=z).card≤h:=by
  let f:Polynomial F:=X^h-C z
  have B:f.natDegree=h:=by
    rw [show f=X^h-C z from rfl,natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
    rw [natDegree_C,natDegree_X_pow];exact L
  have K:f≠0:=by
    intro W
    rw [W,natDegree_zero] at B
    omega
  have W:((nz p).filter fun r=>r^h=z) ⊆ f.roots.toFinset:=by
    intro r I
    rw [Multiset.mem_toFinset,mem_roots K,IsRoot]
    simp [f,(mem_filter.mp I).2]
  exact (card_le_card W).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq B))

theorem some_sign (H:p=2*h+1) (L:0<h) (z:F) : ∃u∈nz p, u^h≠z:=by
  by_contra! R
  have B:=few L z
  rw [filter_true_of_mem R,nz_card] at B
  omega

theorem many (H:p=2*h+1) (L:0<h) :
    h≤((nz p).filter fun r=>r^h=1).card:=by
  have E: ((nz p).filter fun r=>¬r^h=1)⊆((nz p).filter fun r=>r^h=(-1:F)):=by
    intro r R
    obtain ⟨J,T⟩:=mem_filter.mp R
    exact mem_filter.mpr ⟨J,(signs H (mem_erase.mp J).1).resolve_left T⟩
  have B:=(card_le_card E).trans (few L (-1))
  have D:=card_filter_add_card_filter_not (s:=nz p) (fun r=>r^h=1)
  rw [nz_card] at D
  omega

theorem two_ne (L:2<p) : (2:F)≠0:=by
  have H:(2:ℕ)≠0:=by decide
  exact_mod_cast (show ((2:ℕ):F)≠0 from fun G=>H (by
    have :=(ZMod.natCast_eq_natCast_iff 2 0 p).mp (G.trans (Nat.cast_zero.symm))
    exact this.eq_of_lt_of_lt L (by omega)))

end
end Triangle

end Torus.Projection.Energy.Fill
