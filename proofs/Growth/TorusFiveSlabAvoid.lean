import TorusFiveSlabMoving
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.early {M N:ℤ} (A:F.Inside k y P) (lt:d<b)
    (Q:M ≡ P.val [ZMOD (3^b:ℕ)]) (E:N ≡ M [ZMOD (3^d:ℕ)])
    (diff:dig 3 (3^d) N ≠ dig 3 (3^d) M)
    (avoid:∀w,¬Line 3 (3^(b+2)) (loc u M) (loc v N) (loc w (F.h (i,y,w)))):
    F.Away i y d M:=by
  intro w h
  have B:F.Here k y d M:=fun l=>baseEq lt.le ((Board.inside_iff.mp A l).trans Q.symm)
  have C:=B.transfer h (by decide)
  have G (s t:ZMod 3):dig 3 (3^d) (F.h (k,y,s))=dig 3 (3^d) (F.h (k,y,t)):=
    digitEq (by decide) lt ((Board.inside_iff.mp A s).trans (Board.inside_iff.mp A t).symm)
  have K (s t:ZMod 3):dig 3 (3^d) (F.h (i,y,s))=dig 3 (3^d) (F.h (i,y,t)):=by
    by_cases ne:k=i
    · subst k;exact G s t
    exact ((F.sheet univ y).split (by decide) (mem_univ k) (mem_univ i) ne).calm B C G s t
  let c:=(v-u)/(dig 3 (3^d) N-dig 3 (3^d) M)
  let r:=u+(dig 3 (3^d) (F.h (i,y,w))-dig 3 (3^d) M)*c
  apply avoid r
  apply Fair.ray (c:=c) E (C r)
  · unfold c;field_simp [sub_ne_zero.mpr diff]
  rw [K r w];exact add_sub_cancel_left _ _

theorem Board.outward2 (xy:x≠y)
    (A:F.Inside i x P) (L:¬F.Moves i x b) (R:F.SwitchRow k x y P)
    (eq:F.S (i,x,u)=F.S (j,x,v)) (out:F.rootAt x j v≠P):
    i≠j ∧ i≠k ∧ j≠k ∧ F.Away i y b P.val ∧
    F.Outward (i,x) (j,x) (i,y) ∧ F.Outward (j,x) (i,x) (j,y) ∧
    F.Outward (j,x) (k,y) (j,y):=by
  have ij:i≠j:=fun e=>out (e ▸ A v)
  have jk:j≠k:=fun e=>out (e.symm ▸ R.left v)
  obtain ⟨d,l,H,h,_⟩:=F.corridor (by decide) (A.solid L) ij
  have D:d<b:=by
    by_contra! e
    exact out (((ZMod.intCast_eq_intCast_iff _ _ _).mpr (baseEq e (H u v).symm)).trans (A u))
  have Q:=Board.inside_iff.mp A u
  have E (w z):F.h (k,y,w) ≡ F.h (i,x,z) [ZMOD (3^d:ℕ)]:=
    baseEq D.le ((Board.inside_iff.mp R.right w).trans (Board.inside_iff.mp A z).symm)
  have T (r:Fin t) (hr:r=i ∨ r=j): F.Away r y d (F.h (i,x,u)):=by
    refine Board.early (u:=u) (v:=v) R.right D Q (H u v).symm (h u v).symm ?_
    intro w W
    have X:=F.ok (i,x,u) (j,x,v) (r,y,w) (by simp [ij]) (by simp [xy]) (by simp [xy])
      (Fair.twin eq) W
    exact hr.elim (fun a=>X.2.1 a.symm) (fun a=>X.2.2 a.symm)
  have C:=T i (.inl rfl)
  have V:=T j (.inr rfl)
  have J (m):=H u m
  have I (m):=(H m v).trans (H u v).symm
  refine ⟨ij,fun e=>C 0 (e.symm ▸ E 0 u),jk,fun w W=>C w (baseEq D.le (W.trans Q.symm)),?_,?_,?_⟩
  · intro a b
    exact chase (H a a).symm (fun W=>C b (W.trans (I a)))
  · intro a b
    exact chase (H a a) (fun W=>V b (W.trans (J a).symm))
  intro a b
  exact chase ((E a u).trans (J a)) (fun W=>V b (W.trans (J a).symm))

#print axioms Board.outward2

end
end Torus.Duplex.Ridge
