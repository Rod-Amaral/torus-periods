import TorusFiveArborAlignSix
import TorusFiveArborWithinSix
import TorusFiveArborIncline
import TorusFiveWingIndex
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def outer6 (n:ℕ):Prop:=n≤9 ∨ (16≤n ∧ n≤18) ∨ 25≤n

theorem outer6.bucket {n:ℕ} (H:outer6 n) (L:9<n) (U:n≤27):
    ∃a:ℕ,(a=18 ∨ a=27) ∧ a-2≤n ∧ n≤a:=by
  rcases H with E|E|E
  · omega
  · exact ⟨18,.inl rfl,E⟩
  exact ⟨27,.inr rfl,E,U⟩

theorem big6 (cap:Plan z B C) (g:3<B) (D:∀i:K,bulk z i p 3=27)
    (Q:∀i:K,encode (sheet z p i)∈matrix6):
    9<fund z C p 3 1 ∧ 9<fund z C p 3 2:=by
  have P (i u:K):sheet z p i u≤18:=by
    have V:∀w∈matrix6,∀v:K,row w v≤18:=by decide +kernel
    simpa only [decode] using V _ (Q i) u
  have A:incline (27-fund z C p 3 1) (sheet z p) 1:=by
    intro i u W
    have:=(sheetLimit cap g W).1
    have:=low_fund z C p 3 1
    omega
  have F:incline (27-fund z C p 3 2) (sheet z p) 2:=by
    intro i u W
    have:=(sheetLimit cap g W).2
    have:=low_fund z C p 3 2
    omega
  have S:(∑i:K,∑u:K,sheet z p i u)=81:=by
    simp only [sheet,census3,D,sum_const,card_univ,ZMod.card,smul_eq_mul]
  have:=A.total P
  have:=F.total P
  omega

theorem disallow6 (cap:Plan z B C) (g:3<B) (E:paid z C p 3=153)
    (D:∀i:K,bulk z i p 3=27)
    (Q:∀i:K,encode (sheet z p i)∈matrix6 ∧ ∀v:K,10≤sheet z p i v →
      local6 z C p i v∈shapes6 (sheet z p i v))
    (X:outer6 (fund z C p 3 1)) (Y:outer6 (fund z C p 3 2)):False:=by
  obtain ⟨P,T⟩:=big6 cap g D (fun i=>(Q i).1)
  obtain ⟨s,R,I⟩:=X.bucket P (low_fund _ _ _ _ _)
  obtain ⟨t,Z,J⟩:=Y.bucket T (low_fund _ _ _ _ _)
  have W:withinSix (sheet z p) s t:=by
    intro h u L
    obtain ⟨A,F⟩:=sheetLimit cap g L
    exact sheetEscapes (limit6 cap g E (D (h+1)) (D (h-1)) L) ((Q h).2 u) A F I J L
  apply W.impossible (fun i=>(Q i).1)
  rcases R with rfl|rfl <;> rcases Z with rfl|rfl
  · exact failsLow
  · exact failsHalf
  · exact failsHigh
  exact failsFull

theorem atAll6 (D:∀i:K,bulk z i p 3=27) (a:ℕ) (g:a<81):
    z a≡p [ZMOD (3:ℤ)^3]:=by
  have H:=mem_range.mpr g
  rw [←all_idx] at H
  obtain ⟨⟨h,i,j,k⟩,_,rfl⟩:=mem_image.mp H
  have W:=D h
  rw [bulk,sum3 _ i] at W
  have F:hits z h i p 3=9:=by
    have:=upper_hit z h (i+1) p 1
    have:=upper_hit z h (i-1) p 1
    have:=upper_hit z h i p 1
    norm_num at *
    omega
  exact hit_all (d:=1) F j k

theorem Ordinary.forced (H:Ordinary z B C p x y):
    (∀a<81,z a≡z 0 [ZMOD (3:ℤ)^3]) ∧ ¬(outer6 (C 0 3 1) ∧ outer6 (C 0 3 2)):=by
  obtain ⟨u,F⟩:=H.aligned
  have D:=fun i=>H.mass6 (F i)
  have W:=atAll6 D 0 (by decide)
  refine ⟨fun a g=>(atAll6 D a g).trans W.symm,?_⟩
  have T (r:K) (V:r≠0):fund z C (augment p 2 u) 3 r=C 0 3 r:=
    account_at H.site.state (by decide) H.high.le (.inl V) W
  rintro ⟨X,Y⟩
  rw [←T _ (by decide)] at X Y
  exact disallow6 H.site.state H.high (H.expense u) D (fun i=>H.report (F i) central6 central6) X Y

#print axioms Ordinary.forced

end Torus.Pencil.Fuse.Arbor
