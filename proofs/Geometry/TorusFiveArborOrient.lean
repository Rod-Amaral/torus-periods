import TorusFiveArborPermit
import TorusFiveWingOrient
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def works (a b c:Bundle) (x y:ℕ):Prop :=
  ∃s∈a.2,∀u:K,0<row a.1 u →
    let d:=row b.1 (u+1)+row c.1 (u-1)
    let e:=row b.1 (u+2)+row c.1 (u-2)
    d+x≤27 ∧ e+y≤27 ∧ shifted (row s u%100) d e (row b.1 u+row c.1 u) x y
set_option synthInstance.maxSize 5000
instance (a b c:Bundle) (x y:ℕ):Decidable (works a b c x y):=by unfold works;infer_instance

theorem permits.shift (H:permits M x y) (v:K):permits (shiftCols M v) x y:=by
  intro i u
  simpa only [shiftCols,beam,masses,add_right_comm u _ v,show u-1+v=u+v-1 by ring,
    show u-2+v=u+v-2 by ring,show u-0+v=u+v-0 by ring] using H i (u+v)

theorem permits.flip (H:permits M x y):permits (reflect M) y x:=by
  intro i u U
  have E (r:K):beam (masses (reflect M)) i u r=beam (masses M) i (-u) (-r):=by
    simp only [reflect,masses,beam,neg_add,sub_eq_add_neg]
  rw [E,E,E,neg_zero,show -(1:K)=2 by decide,show -(2:K)=1 by decide]
  obtain ⟨A,B,C⟩:=H i (-u) U
  refine ⟨B,A,?_⟩
  intro d D W V Z
  exact C d D (by omega) (by omega) (by omega)

theorem orientBy (H:permits M x y) (i:K):
    ∃N x' y', (x'=x ∧ y'=y ∨ x'=y ∧ y'=x) ∧ permits N x' y' ∧ (∀j:K,arrangementOf (N j)=arrangementOf (M j)) ∧
      orderOK (countsOf (encode (N i))):=by
  obtain ⟨v,_,T⟩:=exists_min_image univ (masses M i) univ_nonempty
  have P:=T (1+v) (mem_univ _)
  have Q:=T (2+v) (mem_univ _)
  rcases le_total (masses M i (1+v)) (masses M i (2+v)) with D|D
  · refine ⟨shiftCols M v,x,y,.inl ⟨rfl,rfl⟩,H.shift v,fun j=>order_shift _ _,?_⟩
    change masses M i (0+v)≤masses M i (1+v) ∧ masses M i (1+v)≤masses M i (2+v)
    rw [zero_add]
    exact ⟨P,D⟩
  refine ⟨reflect (shiftCols M v),y,x,.inr ⟨rfl,rfl⟩,(H.shift v).flip,
    fun j=>(flip_order _ _).trans (order_shift _ _),?_⟩
  change masses M i (-0+v)≤masses M i (-1+v) ∧ masses M i (-1+v)≤masses M i (-2+v)
  rw [neg_zero,zero_add,show -(1:K)=2 by decide,show -(2:K)=1 by decide]
  exact ⟨Q,D⟩

theorem works_at {a b c:Bundle} (H:permits M x y) (P:represents (encode (M i)) a)
    (Q:represents (encode (M (i+1))) b) (R:represents (encode (M (i-1))) c):
    works a b c x y:=by
  refine ⟨_,P.1,?_⟩
  intro u U
  rw [P.read] at U
  simp only [decode,Q.read,R.read]
  simpa only [masses,beam,add_zero,sub_zero] using H i u U


#print axioms orientBy
#print axioms works_at

end Torus.Pencil.Fuse.Arbor
