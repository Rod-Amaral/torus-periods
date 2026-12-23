import TorusFiveArborReachSplit
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

theorem clash (D:LimitedAt z i r) (G:LimitedAt z l r) (li:l≠i)
    (E:z (put i 0)≡z (put l 0) [ZMOD (3:ℤ)^3]):False:=by
  obtain ⟨k,u,N,P⟩:=D.first.duplicate (by decide)
  have F:=(D.same u k).mpr P
  have B (t:T):base z l t≡base z i k [ZMOD (3:ℤ)^3]:=by
    have A:z (put i 0)≡base z i k [ZMOD (3:ℤ)^3]:=by
      rw [base,pt3,Int.modEq_iff_dvd,D.diff (by decide) (put_lt k (by decide:0<3^3))]
      exact dvd_mul_right _ _
    have C:z (put l 0)≡base z l t [ZMOD (3:ℤ)^3]:=by
      rw [base,pt3,Int.modEq_iff_dvd,G.diff (by decide) (put_lt t (by decide:0<3^3))]
      exact dvd_mul_right _ _
    exact C.symm.trans (E.symm.trans A)
  rcases G.deep.split _ B (r*(i-l)) (mul_ne_zero D.nr (sub_ne_zero.mpr li.symm)) with
    ⟨t,T1⟩|⟨t,T1⟩
  · exact D.deep.noTwin G.deep li N T1.symm (F.trans T1.symm)
  have U:=G.limited _ (put_lt t (by decide:0<3^3))
  rw [load_step G.lip] at U
  have V:2*3^3≤cross 4 3 r z l (put t 0):=by
    apply pairCross li.symm N 3 3
    intro j e y hy
    have H:z (pt3 i j y)≡base z i k [ZMOD (3:ℤ)^4]:=by
      have W:=(D.deep.stable j hy).of_dvd (pow_dvd_pow _ (by decide:4≤6))
      rcases e with rfl|rfl
      · exact W
      exact W.trans F
    rw [matchAt,show 0+1+3=4 by decide,mul_assoc]
    apply ((H.sub (Int.ModEq.refl (base z l t))).trans T1).trans
    rw [pow_succ]
    apply Int.ModEq.mul_left'
    rw [show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
  norm_num at V
  omega

#print axioms clash

end Torus.Pencil.Trio.Reach
