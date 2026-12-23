import TorusFiveArborBig
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem Round.light (R:Round z B C q h 0 914) (D:farther z h q 3 0=27)
    (A:4≤farther z h q 3 1) (E:4≤farther z h q 3 2):
    viewAt z C q h 2:=by
  obtain ⟨f,P,Q⟩:=R.source
  have W:=Q (by decide)
  have L:=loss_eq z C q 1
  have J:=loss_eq z C q 2
  rw [R.left,add_zero] at L
  rw [R.right,add_zero] at J
  have V:=rowEarly (d:=2) R.plan R.high h q
  have S:=R.sum
  have T:=R.four
  have F:remain z C h q 3=18:=by unfold remain;rw [D,show (3:ℕ)+1=4 by decide];omega
  have X:avail z C h q 3 1<8:=by unfold avail;omega
  have Y:avail z C h q 3 2<8:=by unfold avail;omega
  have H:avail z C h q 3 1+avail z C h q 3 2≤9:=by unfold avail;omega
  apply verifyRows P V
  · rw [show (2:ℕ)+1=3 by decide,F]
    exact nineInfo _ W ⟨_,X⟩ ⟨_,Y⟩ H
  rw [show (2:ℕ)+1=3 by decide,F]
  exact nineInfo _ W ⟨_,Y⟩ ⟨_,X⟩ ((Nat.add_comm _ _).trans_le H)

theorem Round.three {n:ℕ} (R:Round z B C q h 4 n) (D:farther z h q 3 0=18)
    (A:farther z h q 3 1≤23) (E:farther z h q 3 2≤23)
    (K0:n=900 ∨ tight n):
    viewAt z C q h (if n=900 then 5 else 4):=by
  obtain ⟨f,P,Q⟩:=R.source
  have L:=loss_eq z C q 1
  have J:=loss_eq z C q 2
  rw [R.left] at L
  rw [R.right] at J
  have V:=rowEarly (d:=2) R.plan R.high h q
  have S:=R.sum
  have T:=R.four
  have F:remain z C h q 3=23:=by unfold remain;rw [D,show (3:ℕ)+1=4 by decide];omega
  have H:avail z C h q 3 1+avail z C h q 3 2≤3:=by unfold avail;omega
  have W (u v:ℕ) (U:u+v≤3):verifiedAt (arrangementOf f) u v 23 (if n=900 then 5 else 4):=by
    rcases K0 with rfl|K0
    · exact looseInfo _ (Q (by decide)) ⟨u,by omega⟩ ⟨v,by omega⟩ U
    rcases K0 with rfl|rfl
    · exact pairInfo 913 (by decide) _ (Q (by decide)) ⟨u,by omega⟩ ⟨v,by omega⟩ U
    exact pairInfo 914 (by decide) _ (Q (by decide)) ⟨u,by omega⟩ ⟨v,by omega⟩ U
  apply verifyRows P V <;> rw [show (2:ℕ)+1=3 by decide,F]
  · exact W _ _ H
  exact W _ _ ((Nat.add_comm _ _).trans_le H)

#print axioms Round.light
#print axioms Round.three

end Torus.Pencil.Fuse.Arbor
