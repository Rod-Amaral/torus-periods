import TorusFiveArborRound
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

variable {m n:ℕ}
def viewAt (z:ℕ→ℤ) (C:Policy 3) (q:ℤ) (h:K) (k:ℕ):Prop :=
  displays (layout z C h q 2) (avail z C h q 3 1) (avail z C h q 3 2) k

theorem Round.big (R:Round z B C q h 0 1806) (D:farther z h q 3 0=18):
    viewAt z C q h 1:=by
  obtain ⟨f,P,Q⟩:=R.source
  have E:arrangementOf f=(3738,3738,3738):=List.mem_singleton.mp (Q (by decide))
  have L:=loss_eq z C q 1
  have J:=loss_eq z C q 2
  rw [R.left,add_zero] at L
  rw [R.right,add_zero] at J
  have K0:¬(payable (layout z C h q 2) 0 7 6 ∨ payable (layout z C h q 2) 7 0 6):=by
    obtain ⟨A,B,C0,T⟩:=heavy_min
    obtain ⟨i,U,W⟩:=arrangementOf.order f _ E
    have V:f (i+1)=3738 ∧ f (i-1)=3738:=W.elim id And.symm
    have G:=T _ (P.get U A) _ (P.get V.1 B) _ (P.get V.2 C0)
    rw [in_order] at G
    exact fun H=>H.elim (fun d=>G.1 (d.shift i)) (fun d=>G.2 (d.shift i))
  have S:=R.sum
  have A:farther z h q 3 1≤18:=by
    by_contra! L0
    exact K0 (.inr (adjust R.plan R.high R.bill (by omega) (by omega)
      (by rw [R.left,R.right];omega)))
  have F:farther z h q 3 2≤18:=by
    by_contra! L0
    exact K0 (.inl (adjust R.plan R.high R.bill (by omega) (by omega)
      (by rw [R.left,R.right];omega)))
  have V:=rowEarly (d:=2) R.plan R.high h q
  have T:=R.four
  apply verifyRows P V
  all_goals
    change verifiedAt _ (avail _ _ _ _ 3 _) (avail _ _ _ _ 3 _) (remain _ _ _ _ 3) _
    unfold avail remain
    rw [E,L,J,show paid z C q (3+1)=216 by omega,
      show farther z h q 3 1=18 by omega,show farther z h q 3 2=18 by omega,D]
    exact heavyInfo

#print axioms Round.big

end Torus.Pencil.Fuse.Arbor
