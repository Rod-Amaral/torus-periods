import TorusFiveArborTiltLaw
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Law
variable {M:Type} [AddCommGroup M] {w:ι→M} {u:ℤ→ℤ} {S:AddSubgroup M}

theorem beam_weight (x y:ℤ) (w:M):
    (∑t:Fin m,if x ≡ (t.val:ℤ)*y [ZMOD m] then w else 0)=hits m x y • w:=by
  simp only [hits,sum_smul,ite_smul,one_smul,zero_smul]

theorem hits_shift {x y z:ℤ} (e:y ≡ z [ZMOD m]):hits m x y=hits m x z:=by
  unfold hits
  apply sum_congr rfl
  intro t _
  have K:=e.mul_left t.val
  have E:x ≡ (t.val:ℤ)*y [ZMOD m] ↔ x ≡ (t.val:ℤ)*z [ZMOD m]:=
    ⟨fun h=>h.trans K,fun h=>h.trans K.symm⟩
  simp only [E]

theorem hits_compatible (hm:0<m) (U:Local m u) (x y z:ℤ):
    hits m (x-u z) (y-z)=hits m (x-u y) (y-z):=by
  have D:=(Int.gcd_dvd_right (y-z) (m:ℤ))
  have L:=U ((y-z).gcd m) (Int.ofNat_dvd.mp D) z y
    (Int.modEq_iff_dvd.mpr (Int.gcd_dvd_left _ _))
  rw [hits_eq hm,hits_eq hm]
  simp only [←Int.modEq_iff_dvd]
  simp only [show u z ≡ x [ZMOD ↑((y-z).gcd m)] ↔ u y ≡ x [ZMOD ↑((y-z).gcd m)] from
    ⟨fun h=>L.symm.trans h,fun h=>L.trans h⟩]

theorem total_hits [NeZero m] (U:Local m u) (x y:ℤ):
    (∑z:ZMod m,hits m (x-u z.val) (y-z.val))=
    ∑z:ZMod m,hits m (x-u y) z.val:=by
  rw [←Equiv.sum_comp (Equiv.subLeft (y:ZMod m))
    (fun z:ZMod m=>hits m (x-u y) z.val)]
  apply sum_congr rfl
  intro z _
  rw [hits_compatible (NeZero.pos m) U]
  apply hits_shift
  rw [←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
  rfl

#print axioms total_hits

end Law

end Torus.Projection
