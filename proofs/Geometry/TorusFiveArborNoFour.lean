import TorusFiveArborPairedClash
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

set_option maxHeartbeats 1300000
theorem Level.noFour (H:Level z B C p) (g:4<B) (P:Main (design z p) u 1 1)
    (X:loss z C (augment p 2 u) 1=4) (Y:loss z C (augment p 2 u) 2=4)
    (F:∀v:K,restricted z C (augment (augment p 2 u) 3 v)):False:=by
  have g3:3<B:=by omega
  obtain ⟨_,i,v,A,D,E⟩:=H.paired g3 P X Y
  let M:=Plate z C p u
  let q:=augment (augment p 2 u) 3 v
  have L (h:K):M h v=900 ∨ tight (M h v):=by
    have T:=mem_univ h
    rw [(Group.trio i).1] at T
    simp only [mem_insert,mem_singleton] at T
    rcases T with rfl|rfl|rfl
    · exact A
    · exact .inr D
    exact .inr E
  have Z (h:K):masses M h v=9:=by
    rcases L h with e|e|e <;> rw [masses,e]
  have T (h:K):viewAt z C q h (if M h v=900 then 5 else 4):=by
    apply (H.roundAt g3 P X Y h v rfl).three _ _ _ (L h)
    · rw [plateBeam z C,beam,add_zero,sub_zero,Z,Z]
    all_goals
      obtain ⟨R,S,_⟩:=H.permitted g3 u h v (by rw [Z];decide)
      rw [X] at R
      rw [Y] at S
      rw [plateBeam z C]
      omega
  have S:=(H.roundAt g3 P X Y i v rfl).four
  apply pairedClash (h:=i) H.site.state g (by omega) (F v)
  · have:=T i
    split at this
    · exact .inl this
    exact .inr this
  · have N:M (i+1) v≠900:=by change tight (M (i+1) v) at D;unfold tight at D;omega
    simpa only [ite_eq_right N] using T (i+1)
  have N:M (i-1) v≠900:=by change tight (M (i-1) v) at E;unfold tight at E;omega
  simpa only [ite_eq_right N] using T (i-1)

#print axioms Level.noFour

end Torus.Pencil.Fuse.Arbor
