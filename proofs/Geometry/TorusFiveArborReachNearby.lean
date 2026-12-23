import TorusFiveArborReachGlobal
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

theorem Deep.outside (D:Deep z i) (G:Deep z l) (li:l≠i)
    (E:z (put i 0)≡z (put l 0) [ZMOD (3:ℤ)^3]) (uk:u≠k)
    (R:root 3 (trim 4 z i) u=root 3 (trim 4 z i) k) (N:r≠0):
    cross 4 3 r z i (put k 0)≠0:=by
  rcases G.split _ (fun t=>(D.align G.toCell E k t).symm)
    (r*(i-l)) (mul_ne_zero N (sub_ne_zero.mpr li.symm)) with ⟨t,P⟩|⟨t,P⟩
  · exact False.elim (D.noTwin G li uk P.symm (((D.same u k).mpr R).trans P.symm))
  intro e
  apply no_match li (put_lt t (by decide:0<3^3)) e
  rw [matchAt,show 0+1+3=4 by decide,mul_assoc]
  have F:=P.neg
  rw [neg_sub,←mul_neg] at F
  apply F.trans
  rw [pow_succ]
  apply Int.ModEq.mul_left'
  rw [show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_natCast,put_cast,
    ZMod.natCast_zmod_val]
  ring

theorem Deep.nearby (D:Deep z i) (G:Deep z l) (li:l≠i)
    (E:z (put i 0)≡z (put l 0) [ZMOD (3:ℤ)^3]) (uk:u≠k)
    (R:root 3 (trim 4 z i) u=root 3 (trim 4 z i) k):
    trim 4 z i (put k 0)≡trim 4 z i (put u 0) [ZMOD (3:ℤ)^2]:=by
  have P:0<3^3:=by decide
  have A:trim 4 z i (put k 0)≡trim 4 z i (put u 0) [ZMOD (3:ℤ)^1]:=by
    rw [pow_one,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3,
      residue D.first.lip,residue D.first.lip]
    exact R.symm
  by_contra v
  obtain ⟨r,N,M⟩:=nextMatch uk A v
  have B:=D.outside G li E uk R N
  have V:=load_any (d:=3) D.H.free (put_lt i (put_lt k P)) N
  rw [D.flow (put_lt k P) 1,load_step D.first.lip] at V
  have U:27≤cross 3 1 r (trim 4 z i) k 0:=by
    rw [cross]
    apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ u))
    apply le_trans (show 27≤∑_∈range (3^3),1 by simp)
    apply sum_le_sum
    intro y hy
    refine (ite_eq_left ⟨uk,M 0 y _ _ (Int.ModEq.refl _) ?_⟩).ge
    rw [Int.modEq_iff_dvd,(D.deeper u).diff (mem_range.mp hy) P]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide:1+1≤3)) _
  norm_num at V
  omega

#print axioms Deep.nearby

end Torus.Pencil.Trio.Reach
