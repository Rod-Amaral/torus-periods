import TorusFiveArborReachStill
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

theorem Cell.still (D:Cell z i) (V:¬Active (root 3 (trim 4 z i))) (hx:x<3^4):
    z (put i x)≡z (put i 0) [ZMOD (3:ℤ)^4]:=by
  have E:=fixed_low D.first.lip V 3
  rw [Int.modEq_iff_dvd,D.diff hx (by decide),pow_succ _ 3]
  exact mul_dvd_mul_left _ (E x hx 0 (by decide))

theorem Cell.repeat (D:Cell z i) (G:Cell z l) (li:l≠i)
    (E:z (put i 0)≡z (put l 0) [ZMOD (3:ℤ)^3])
    (V:¬Active (root 3 (trim 4 z i))) (uk:u≠k)
    (R:root 3 (trim 4 z l) u=root 3 (trim 4 z l) k):
    z (put i 0)≡base z l k [ZMOD (3:ℤ)^4]:=by
  have A:z (put l 0)≡base z l k [ZMOD (3:ℤ)^3]:=by
    rw [base,pt3,Int.modEq_iff_dvd,G.diff (by decide) (put_lt k (by decide:0<3^3))]
    exact dvd_mul_right _ _
  by_contra v
  obtain ⟨r,N,M⟩:=nextMatch li (E.trans A) v
  obtain ⟨x,hx,L⟩:=D.first.half (by decide:0<3) (fixed_low D.first.lip V 3)
    (by rw [show 3+1=4 by decide,Fuse.Wing.tenth];decide) N
  have B:2*3^3≤cross 4 3 r z i x:=by
    apply pairCross li uk 3 3
    intro t e y hy
    apply M _ _ _ _ (D.still V hx)
    rcases e with rfl|rfl
    · exact G.block _ hy
    exact (G.block _ hy).trans ((G.same _ _).mpr R)
  have C:=load_any (d:=3) D.H.free (put_lt i hx) N
  rw [D.flow hx 1] at C
  norm_num at B C L
  omega

theorem Cell.five (D:Cell z i) (G:Cell z l) (li:l≠i)
    (E:z (put i 0)≡z (put l 0) [ZMOD (3:ℤ)^3])
    (V:¬Active (root 3 (trim 4 z i))):
    (∀x<3^4,z (put i x)≡z (put i 0) [ZMOD (3:ℤ)^4]) ∧
    ∃k u:T,u≠k ∧ ∀t:T,t=k ∨ t=u → ∀x<3^3,z (pt3 l t x)≡z (put i 0) [ZMOD (3:ℤ)^4]:=by
  obtain ⟨k,u,N,P⟩:=G.first.duplicate (by decide)
  have A:=D.repeat G li E V N P
  refine ⟨fun _ h=>D.still V h,k,u,N,?_⟩
  rintro t (rfl|rfl) x hx
  · exact (G.block _ hx).trans A.symm
  exact ((G.block _ hx).trans ((G.same _ _).mpr P)).trans A.symm

#print axioms Cell.five

end Torus.Pencil.Trio.Reach
