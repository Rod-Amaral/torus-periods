import TorusFiveArborLight
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

abbrev columns4 (z:ℕ→ℤ) (q:ℤ):Map':=fun h=>Wing.strip z h q 4
def trace3 (z:ℕ→ℤ) (C:Policy 3) (q:ℤ) (h:K) :=
   profileOf (layout z C h q 2) (avail z C h q 3 1) (avail z C h q 3 2)

theorem beam4 (z:ℕ→ℤ) (h:K) (q:ℤ) (u r:K):
    farther z h (augment q 4 u) 4 r=beam (columns4 z q) h u r:=by
  have P (g s:K):bulk z g (augment (augment q 4 u) 4 s) 5=Wing.strip z g q 4 (u+s):=
    sum_congr rfl fun i _=>hits_eq _ _ _ _ (aug_plus q 4 u s)
  unfold farther Wing.strip beam
  rw [P,P,←sub_eq_add_neg]

theorem included4 (C:Policy 3) (H:0<columns4 z q h u):
    included (layout z C h (augment q 4 u) 3):=by
  obtain ⟨i,J⟩:∃i:K,0<hits z h i (augment q 4 u) 5:=by
    by_contra! L
    exact H.ne' (sum_eq_zero (s:=univ) (fun i _=>Nat.eq_zero_of_le_zero (L i)))
  obtain ⟨w,W⟩:∃w:K,0<tag z h i (augment q 4 u) 5 w:=by
    by_contra! L
    have P:=census z h i (augment q 4 u) 3
    rw [sum_eq_zero (fun k _=>Nat.eq_zero_of_le_zero (L k))] at P
    exact J.ne P
  exact ⟨i,w,lt_of_lt_of_eq W (nextSize z C h i _ 3 w).symm⟩

theorem paid4 {m:ℕ} (H:Plan z B C) (g:4<B)
    (D:paid z C q 4+m=297) (h:K) (f:ℕ→ℕ)
    (E:∀u:K,0<columns4 z q h u → f (columns4 z q h u)≠0 →
       f (columns4 z q h u)∈[1,2,4] ∧ trace3 z C q h u ∈ category (f (columns4 z q h u))):
    pays (columns4 z q h) (columns4 z q (h+1)) (columns4 z q (h-1))
       (fund z C q 4 1) (fund z C q 4 2) m f:=by
  intro u V
  have I:=included4 C V
  obtain ⟨i,l,W⟩:=I
  let s:=augment q 4 u
  obtain ⟨X,Y,T⟩:=atEntry (d:=3) H g.le h i s l W
  have K0:s≡q [ZMOD (3:ℤ)^4]:=(keep q 2 u).symm
  have U (r:K):fund z C s 4 r=fund z C q 4 r:=sameFund z C 4 r K0
  have P (r:K):farther z h s 4 r=beam (columns4 z q) h u r:=beam4 z h q u r
  simp only [show (3:ℕ)+1=4 by decide,show (3:ℕ)+2=4+1 by decide,pay_next z C s 4,
    pay_same z C K0,U,P,beam,add_zero,sub_zero] at X Y T
  refine ⟨by omega,by omega,?_,V.ne'⟩
  intro N
  obtain ⟨A,J⟩:=E u V N
  have Q:=checkCost (fee4 _ A _ J) (travel (d:=2) H (by omega) h q u)
    (rowEarly (d:=3) H g h s) (Arbor.nine _ _ _ _ _ _) (Arbor.nine _ _ _ _ _ _)
  change cost4 _ (avail z C h s 4 1) (avail z C h s 4 2)≤remain z C h s 4 at Q
  unfold avail at Q
  simp only [U,P,beam] at Q
  omega

#print axioms paid4

end Torus.Pencil.Fuse.Arbor
