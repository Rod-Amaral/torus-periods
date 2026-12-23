import TorusFiveArborVerify
import TorusFiveArborClean
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem clean.shift (H:clean M x) (v:K):clean (shiftCols M v) x:=by
  refine ⟨H.1.shift v,?_⟩
  intro i u
  simpa only [shiftCols,beam,masses,add_right_comm u _ v,show u-1+v=u+v-1 by ring,
    show u-2+v=u+v-2 by ring,show u-0+v=u+v-0 by ring] using H.2 i (u+v)

theorem clean.flip (H:clean M x):clean (reflect M) x:=by
  refine ⟨H.1.flip,?_⟩
  intro i u
  have E (r:K):beam (masses (reflect M)) i u r=beam (masses M) i (-u) (-r):=by
    simp only [reflect,masses,beam,neg_add,sub_eq_add_neg]
  rw [E,E,E,neg_zero,show -(1:K)=2 by decide,show -(2:K)=1 by decide]
  intro d D W V Z
  exact H.2 i (-u) d D (by omega) (by omega) Z

theorem clean.accord {a b c:Bundle} (H:clean M x) (P:represents (encode (M i)) a)
    (Q:represents (encode (M (i+1))) b) (R:represents (encode (M (i-1))) c):
    accords (encode (M i)) a b c x:=by
  intro u U
  rw [P.read] at U
  simp only [decode,Q.read,R.read]
  obtain ⟨A,B,C⟩:=H.1 i u U
  refine ⟨A,B,?_,?_⟩
  · simpa only [masses,beam,add_zero,sub_zero] using C
  simpa only [masses,beam,add_zero,sub_zero] using H.2 i u

#print axioms clean.accord

end Torus.Pencil.Fuse.Arbor
