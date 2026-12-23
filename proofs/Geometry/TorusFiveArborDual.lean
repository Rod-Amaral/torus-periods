import TorusFiveArborDue
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def sliceAt (z:ℕ→ℤ) (p:ℤ) (i u:K) (a b:ℕ):=Main (design (child z i) p) u a b

def firstClass (z:ℕ→ℤ) (p:ℤ) (i u:K):=
  sliceAt z p i u 1 1 ∧ weightAt z p i (u+1)=0 ∧ weightAt z p i (u-1)=0
def fifthClass (z:ℕ→ℤ) (p:ℤ) (i u:K):=
  sliceAt z p i u 9 5 ∧ weightAt z p i (u+1)=4 ∧ weightAt z p i (u-1)=4

set_option maxHeartbeats 1300000
theorem Family.triple (F:Family z B C p) (L:leads z p i u):
    firstClass z p i u ∨
    sliceAt z p i u 6 2 ∧ weightAt z p i (u+1)+weightAt z p i (u-1)=1 ∨
    fifthClass z p i u:=by
  obtain ⟨X,Y,A,D⟩:=F.due L
  rcases (survey L).2.2.2 with P|P|P|P|P
  · exact .inl P
  · exact .inr (.inl P)
  · exact ((F.level i).rejectAt F.high P (by decide) (by decide) (by decide) (by decide)
      X Y (testIII ⟨_,Nat.lt_succ_iff.mpr A⟩ ⟨_,Nat.lt_succ_iff.mpr D⟩) (testIII ⟨_,Nat.lt_succ_iff.mpr D⟩ ⟨_,Nat.lt_succ_iff.mpr A⟩)).elim
  · exact ((F.level i).rejectAt F.high P (by decide) (by decide) (by decide) (by decide)
      X Y (testIV ⟨_,Nat.lt_succ_iff.mpr A⟩ ⟨_,Nat.lt_succ_iff.mpr D⟩) (testIV ⟨_,Nat.lt_succ_iff.mpr D⟩ ⟨_,Nat.lt_succ_iff.mpr A⟩)).elim
  exact .inr (.inr P)

theorem Family.dual (F:Family z B C p) (L:leads z p i u):
    firstClass z p i u ∨ fifthClass z p i u:=by
  rcases F.triple L with P|P|P
  · exact .inl P
  · obtain ⟨X,Y,A,D⟩:=F.due L
    have T:once (passX z p i u) (passY z p i u) ∧ once (passY z p i u) (passX z p i u):=by
      unfold once passX passY
      have U:=F.triple (F.commonAt L (i+1))
      have V:=F.triple (F.commonAt L (i-1))
      unfold firstClass fifthClass at U V
      omega
    exact ((F.level i).rejectAt F.high P.1 (by decide) (by decide) (by decide) (by decide)
      X Y (testII ⟨_,Nat.lt_succ_iff.mpr A⟩ ⟨_,Nat.lt_succ_iff.mpr D⟩ T.1) (testII ⟨_,Nat.lt_succ_iff.mpr D⟩ ⟨_,Nat.lt_succ_iff.mpr A⟩ T.2)).elim
  exact .inr P

#print axioms Family.dual

end Torus.Pencil.Fuse.Arbor
