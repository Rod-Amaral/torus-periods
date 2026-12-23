import TorusFiveWingJoin
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem consistent.shift (H:consistent M) (v:K):consistent (shiftCols M v):=by
  intro i u
  simpa only [shiftCols,beam,masses,add_right_comm u _ v,show u-1+v=u+v-1 by ring,
    show u-2+v=u+v-2 by ring,show u-0+v=u+v-0 by ring] using H i (u+v)

def reflect (M:Map') : Map':=fun i u=>M i (-u)
theorem consistent.flip (H:consistent M):consistent (reflect M):=by
  intro i u U
  have E (r:K):beam (masses (reflect M)) i u r=beam (masses M) i (-u) (-r):=by
    simp only [reflect,masses,beam,neg_add,sub_eq_add_neg]
  rw [E,E,E,neg_zero,show -(1:K)=2 by decide,show -(2:K)=1 by decide]
  obtain ⟨A,B,C⟩:=H i (-u) U
  refine ⟨B,A,?_⟩
  unfold safety
  rw [min_comm,max_comm]
  exact C

theorem flip_order (M:Map') (i:K):
    arrangementOf (reflect M i)=arrangementOf (M i):=by
  simp only [arrangementOf,reflect,neg_zero,show -(1:K)=2 by decide,show -(2:K)=1 by decide,
    high3,mid3,low3,Prod.mk.injEq]
  omega

theorem orient (H:consistent M) (i:K):
    ∃N,consistent N ∧ (∀j:K,arrangementOf (N j)=arrangementOf (M j)) ∧
      orderOK (countsOf (encode (N i))):=by
  obtain ⟨v,_,T⟩:=exists_min_image univ (masses M i) univ_nonempty
  have P:=T (1+v) (mem_univ _)
  have Q:=T (2+v) (mem_univ _)
  rcases le_total (masses M i (1+v)) (masses M i (2+v)) with D|D
  · refine ⟨shiftCols M v,H.shift v,fun j=>order_shift _ _,?_⟩
    change masses M i (0+v)≤masses M i (1+v) ∧ masses M i (1+v)≤masses M i (2+v)
    rw [zero_add]
    exact ⟨P,D⟩
  refine ⟨reflect (shiftCols M v),(H.shift v).flip,
    fun j=>(flip_order _ _).trans (order_shift _ _),?_⟩
  change masses M i (-0+v)≤masses M i (-1+v) ∧ masses M i (-1+v)≤masses M i (-2+v)
  rw [neg_zero,zero_add,show -(1:K)=2 by decide,show -(2:K)=1 by decide]
  exact ⟨Q,D⟩

theorem cooperate_at {a b c:Bundle} (H:consistent M) (P:represents (encode (M i)) a)
    (Q:represents (encode (M (i+1))) b) (R:represents (encode (M (i-1))) c):
    cooperate a b c:=by
  refine ⟨_,P.1,?_⟩
  intro u U
  rw [P.read] at U
  simp only [decode,Q.read,R.read]
  simpa only [masses,beam,add_zero,sub_zero] using H i u U

theorem disconnected.deny {m n:ℕ} (W:disconnected m n) (X:m≤9) (Y:n≤9)
    (L:consistent M) (P:arrangementOf (M i)∈forms m)
    (Q:arrangementOf (M (i+1))∈forms n) (R:arrangementOf (M (i-1))∈forms n):False:=by
  obtain ⟨N,H,T,U⟩:=orient L i
  obtain ⟨a,A,D⟩:=bundled X (N i) (by rwa [T])
  obtain ⟨b,B,E⟩:=bundled Y (N (i+1)) (by rwa [T])
  obtain ⟨c,C,F⟩:=bundled Y (N (i-1)) (by rwa [T])
  rw [D.2] at U
  apply W a A U b B c C (cooperate_at H D E F)
  · apply cooperate_at H E
    · rwa [(by decide:∀i:K,i+1+1=i-1) i]
    rwa [add_sub_cancel_right]
  apply cooperate_at H F
  · rwa [sub_add_cancel]
  rwa [(by decide:∀i:K,i-1-1=i+1) i]

#print axioms orient
#print axioms disconnected.deny

end Torus.Pencil.Fuse.Wing
