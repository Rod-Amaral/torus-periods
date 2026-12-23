import TorusFiveArborTiltTrace
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Law
variable {M:Type} [AddCommGroup M] {w:ι→M} {u:ℤ→ℤ} {S:AddSubgroup M}

/-- Any additive constraint on affine selections passes to all compatible
    selections when multiplication by m on the quotient is injective. -/
theorem Straight.every (hm:0<m) (H:Straight m f w V S) (C:Cancel m S) (U:Local m u):
    response m u f w V∈S:=by
  induction m using Nat.strongRecOn with
  | ind m ih=>
    let _:NeZero m:=⟨hm.ne'⟩
    have T:=H.trace U
    let B (z:ZMod m):=(z.val:ℤ).gcd m • response ((z.val:ℤ).gcd m) u f w V
    have K:(∑z∈univ.erase (0:ZMod m),B z)∈S:=by
      apply S.sum_mem
      intro z hz
      have N:0<z.val:=Nat.pos_of_ne_zero (fun e=>(mem_erase.mp hz).1 (by rw [←ZMod.natCast_zmod_val z,e,Nat.cast_zero]))
      have D:Nat.gcd z.val m∣m:=Nat.gcd_dvd_right _ _
      have L:Nat.gcd z.val m<m:=(Nat.le_of_dvd N (Nat.gcd_dvd_left _ _)).trans_lt z.val_lt
      have G:=ih _ L (Nat.pos_of_dvd_of_pos D hm) (H.restrict hm D) (C.of_dvd D) (U.restrict D)
      have E:(z.val:ℤ).gcd m=Nat.gcd z.val m:=by simp only [Int.gcd,Int.natAbs_natCast]
      unfold B
      rw [E]
      exact S.nsmul_mem G _
    have W:B 0∈S:=by
      have E:=S.sub_mem (show (∑z,B z)∈S from T) K
      rwa [←sum_erase_add _ B (mem_univ 0),add_sub_cancel_left] at E
    apply C
    simpa [B] using W

theorem linear_law_iff (hm:0<m) (C:Cancel m S):
    Straight m f w V S ↔ ∀u:ℤ→ℤ,Local m u → response m u f w V∈S:=by
  exact ⟨fun H _ U=>H.every hm C U,fun H t c=>H _ (fun _ _ _ _ E=>(E.mul_left t).add_right c)⟩

#print axioms Straight.every
#print axioms linear_law_iff

end Law

end Torus.Projection
