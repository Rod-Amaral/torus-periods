import TorusFiveArborDoubleTags
namespace Torus.Projection.Box.Cycle.Pattern.Anchor
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {r s h l t:ℕ} {u v w u₁ v₁ w₁:ℕ→Bool}
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {x y z:Item (dims r s)}

def power (h:ℕ) (d:Site):ℕ:=if d=0 then 2 else length h

theorem rejects {A B C:Point} (P:off 3 9 A B C):¬Line 3 9 A B C:=by
  intro L
  let : Decidable (test 3 9 (B.1-A.1) (B.2-A.2) (C.1-A.1) (C.2-A.2)):=by unfold test;infer_instance
  exact excludes (of_decide_eq_true P) (determinant L)

def Linked (h:ℕ) (x y z:Item (dims r s)):Prop:=
  ∀d:Site,Line (dims r s d) (dims r s d^power h d) (pt h x d) (pt h y d) (pt h z d)

theorem Linked.turn (H:Linked h x y z):Linked h y z x:=by
  intro d
  obtain ⟨i,j,u,v,a,b,c,e⟩:=H d
  exact ⟨j-i,-i,u,v,by simpa [sub_mul] using c.sub a,by simpa [sub_mul] using e.sub b,
    by simpa using a.neg,by simpa using b.neg⟩

theorem Linked.same (H:Linked h x y z) {d:Site} (J:d≠0)
    (F:Fork (length h) (string x d) (string y d) (string z d)):x.2 d=y.2 d:=by
  have U:=H d
  simp only [power,pt,ite_eq_right J] at U
  have E:=column (Nat.zero_lt_of_lt (x.2 d).isLt) U F
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [Int.ModEq,Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at E
  exact E

theorem Linked.exclude (H:Linked h x y z) {d:Site} (J:d≠0)
    (F:separates (cat x) (cat y) (cat z) d):False:=by
  have L:x.2 d=y.2 d:=H.same J (F.2.extend _)
  exact F.1 (by rw [bit x d J,bit y d J,L])

theorem Linked.repeat_pair (H:Linked h x y z) (N:x≠y)
    (K:cat x=cat y) (U:cat x≠cat z):False:=by
  obtain ⟨d,J,Y⟩:=apart N K
  exact Y (H.same J (common h K U d))

theorem Linked.one_cat (H:Linked h x y z) (N:x≠y)
    (K:cat x=cat y) (U:cat x=cat z) (F:Fork h (tail x) (tail y) (tail z)):False:=by
  obtain ⟨d,J,Y⟩:=apart N K
  apply Y
  apply H.same J
  unfold string length
  rw [←K,←U]
  exact (F.after _ _).after _ _

theorem block (L:size (dims r s)≤2^h) (A:x≠y) (B:x≠z) (C:y≠z):¬Linked h x y z:=by
  intro H
  by_cases K:cat x=cat y
  · by_cases U:cat x=cat z
    · obtain ⟨d,_,I⟩:=apart B U
      rcases triple (v:=tail y) (different L (x:=x) (y:=z) (fun G=>I (congrFun G d))) with F|F|F
      · exact H.one_cat A K U F
      · exact H.turn.one_cat C (K.symm.trans U) K.symm F
      exact H.turn.turn.one_cat B.symm U.symm (U.symm.trans K) F
    exact H.repeat_pair A K U
  by_cases U:cat x=cat z
  · exact H.turn.turn.repeat_pair B.symm U.symm (by rw [←U];exact K)
  by_cases T:cat y=cat z
  · exact H.turn.repeat_pair C T (Ne.symm K)
  rcases table24 _ _ _ K U T with R|⟨d,J,F|F|F⟩
  · have V:Line 3 9 (fixed (cat x)) (fixed (cat y)) (fixed (cat z)):=H 0
    exact rejects R V
  · exact H.exclude J F
  · exact H.turn.exclude J F
  exact H.turn.turn.exclude J F

#print axioms block

end Torus.Projection.Box.Cycle.Pattern.Anchor
