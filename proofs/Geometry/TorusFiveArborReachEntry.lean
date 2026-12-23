import TorusFiveArborReachStrong
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

theorem Cell.block (D:Cell z i) (k:T) (hx:x<3^3):
    z (pt3 i k x)≡base z i k [ZMOD (3:ℤ)^4]:=by
  rw [pt3,base,pt3,Int.modEq_iff_dvd,D.diff (put_lt k hx) (put_lt k (by decide:0<3^3)),
    pow_succ _ 3,Int.mul_dvd_mul_iff_left (by decide:(3:ℤ)^3≠0),
    ←Int.modEq_iff_dvd,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3,
    residue D.first.lip,residue D.first.lip]

theorem Cell.align (D:Cell z i) (G:Cell z l)
    (E:z (put i 0)≡z (put l 0) [ZMOD (3:ℤ)^3]) (k t:T):
    base z i k≡base z l t [ZMOD (3:ℤ)^3]:=by
  have P:0<3^3:=by decide
  have A:z (put i 0)≡base z i k [ZMOD (3:ℤ)^3]:=by
    rw [base,pt3,Int.modEq_iff_dvd,D.diff (by decide) (put_lt k P)]
    exact dvd_mul_right _ _
  have B:z (put l 0)≡base z l t [ZMOD (3:ℤ)^3]:=by
    rw [base,pt3,Int.modEq_iff_dvd,G.diff (by decide) (put_lt t P)]
    exact dvd_mul_right _ _
  exact A.symm.trans (E.trans B)

theorem Cell.deep (D:Cell z i) (G:Cell z l) (li:l≠i)
    (E:z (put i 0)≡z (put l 0) [ZMOD (3:ℤ)^3])
    (V:Active (root 3 (trim 4 z i))) (U:Active (root 3 (trim 4 z l))):Deep z i:=by
  refine ⟨D,V,?_⟩
  intro k
  obtain ⟨t,W⟩:∃t:T,¬base z i k≡base z l t [ZMOD (3:ℤ)^4]:=by
    by_contra! h
    obtain ⟨t,u,N⟩:=U
    exact N ((G.same t u).mp ((h t).symm.trans (h u)))
  obtain ⟨r,N,M⟩:=nextMatch li (D.align G E k t) W
  have Q:=no_second D.first.lip D.first.free V k
  refine ⟨D.first.lip,Q,quiet_level (D.first.restrict k) Q N ?_⟩
  intro x hx
  have P:cross 4 3 r z i (put k x)≠0:=by
    intro h
    exact no_match li (put_lt t (by decide:0<3^3)) h
      (M _ _ _ _ (D.block k hx) (Int.ModEq.refl _))
  have L:=load_any (d:=3) D.H.free (put_lt i (put_lt k hx)) N
  rw [D.flow (put_lt k hx) 1,load_step D.first.lip] at L
  norm_num at L ⊢
  omega

#print axioms Cell.deep

end Torus.Pencil.Trio.Reach
