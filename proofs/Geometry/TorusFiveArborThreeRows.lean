import TorusFiveArborTwoRows
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Trio
variable {A n:ℕ} {s:K}

theorem rowCapacity (H:Feasible 3 (A+2) n z) (flat:¬Active (root 3 z))
    (N:r≠0) (i j:K):Torus.Tree.cross 1 1 r z i j.val≤3:=by
  have P:=Nat.pow_pos (by decide:0<3) (n:=A)
  have W:=load_any (d:=1) H.free (put_lt i (put_lt j P)) N
  rw [load_step H.lip,scale_cross H.lip flat,pow_succ'] at W
  exact Nat.le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) W) P

theorem fixedBound (ha:0<A) (H:Feasible 3 (A+2) (n+1) z)
    (fit:n≤heightIndex 3 (A+1)+1) (flat:¬Active (root 3 z))
    (v:¬Active (root 3 (child z i))) (nr:r≠0) (j:K) :
    Torus.Tree.cross 1 1 r z i j.val≤1:=by
  have D:=Trio.fixed_low (Lip.sub H.lip i) v A
  have E:=H.cross_half ha fit D nr
  have L:=D.cross_eq H.lip (Nat.pow_pos (by decide:0<3) (n:=A+1))
    (put_lt j (Nat.pow_pos (by decide:0<3) (n:=A))) r
  rw [L,scale_cross H.lip flat,pow_succ',←mul_assoc] at E
  have:=Nat.le_of_mul_le_mul_right E (Nat.pow_pos (by decide:0<3))
  omega

theorem fixedColor (ha:0<A) (H:Feasible 3 (A+2) (n+1) z)
    (fit:n≤heightIndex 3 (A+1)+1) (flat:¬Active (root 3 z))
    (v:¬Active (root 3 (child z i))) (li:l≠i)
    (ut:u≠t) (e:color z l u=color z l t) (j:K):color z l t=color z i j:=by
  obtain ⟨s,si,sl⟩:=Trio.other li
  by_contra ne
  let r:=(color z l t-color z i j)/(l-i)
  have nr:r≠0:=div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr li)
  have m:=fixedBound ha H fit flat v nr j
  have g:color z i j+r*(l-i)=color z l t:=by
    unfold r
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr li)]
    ring
  rw [Trio.hits H.lip flat li si sl j r,g] at m
  have:=Trio.at_least t u ut e
  omega

/-- Every permutation of the three colors is affine. -/
theorem affineThree (li:l≠i) (si:s≠i) (sl:s≠l) (vu:v≠u) (wu:w≠u) (wv:w≠v):
    ∃r:K,r≠0 ∧ u+r*(l-i)=v ∧ u+r*(s-i)=w:=by
  revert i l s u v w
  decide

theorem repeatedTwice (H:Feasible 3 (A+2) n z) (flat:¬Active (root 3 z))
    (li:l≠i) (si:s≠i) (sl:s≠l) (ut:u≠t) (e:color z l u=color z l t)
    (wv:w≠v) (f:color z s w=color z s v) (j:K):
    color z i j=color z l t ∨ color z i j=color z s v ∨ color z l t=color z s v:=by
  by_contra! R
  obtain ⟨r,N,h,g⟩:=affineThree li si sl R.1.symm R.2.1.symm R.2.2.symm
  have U:=rowCapacity H flat N i j
  rw [Trio.hits H.lip flat li si sl j r,h,g] at U
  have:=Trio.at_least t u ut e
  have:=Trio.at_least v w wv f
  omega

#print axioms fixedColor
#print axioms repeatedTwice

end Torus.Pencil.Fuse.Arbor
