import TorusFiveRelayWall
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k:Fin t}
variable [Fact q.Prime]

open Fair (dig baseEq digitEq ray twin)

theorem Board.door (F:Board q a b t) (odd:2<q) (hi:F.Solid (i,x))
    (lt:d<b) (e:F.h (j,x,u) ≡ F.h (i,x,v) [ZMOD (q^d:ℕ)]) :
    ∀ w,F.h (j,x,w) ≡ F.h (j,x,u) [ZMOD (q^(d+1):ℕ)] := by
  intro w
  have P (m n) : F.h (i,x,m) ≡ F.h (i,x,n) [ZMOD (q^b:ℕ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp ((hi m).trans (hi n).symm)
  by_cases n:i=j
  · subst j;exact baseEq lt (P w u)
  obtain ⟨r,_,E,N,G⟩:=F.corridor odd hi n
  rcases lt_trichotomy d r with L|rfl|L
  · exact baseEq L ((E v w).symm.trans (E v u))
  · rw [pow_succ]
    exact Fair.advance ((E v w).symm.trans (E v u)) (G w u)
  exact (N v u (digitEq (Fact.out:q.Prime).pos L e.symm)).elim

theorem Board.avoid (F:Board q a b t) (odd:2<q) (hk:F.Solid (k,y)) (lt:d<b)
    {m n:ℤ} (M:n ≡ m [ZMOD (q^d:ℕ)]) (E:F.h (k,y,0) ≡ m [ZMOD (q^d:ℕ)])
    (N:dig q (q^d) n ≠ dig q (q^d) m)
    (miss:∀ w, ¬ Line q (q^(b+1)) (loc u m) (loc v n) (loc w (F.h (i,y,w)))) :
    ∀ w, ¬ F.h (i,y,w) ≡ m [ZMOD (q^d:ℕ)] := by
  intro w e
  have H := F.door odd hk lt (e.trans E.symm)
  let c:=(v-u)/(dig q (q^d) n - dig q (q^d) m)
  let z:=u+(dig q (q^d) (F.h (i,y,w))-dig q (q^d) m)*c
  apply miss z
  apply ray (c:=c) M ((baseEq (Nat.le_succ d) (H z)).trans e)
  · unfold c;field_simp [sub_ne_zero.mpr N]
  rw [digitEq (Fact.out:q.Prime).pos (Nat.lt_succ_self d) (H z)]
  exact add_sub_cancel_left _ _

def Board.Outward (F:Board q a b t) (P Q R:Row t) : Prop :=
  ∀ u w,Line q (q^(b+1)) (loc u (F.h (pos P u))) (loc u (F.h (pos Q u)))
    (loc w (F.h (pos R w)))

theorem Board.protect (F:Board q a b t) (odd:2<q) (xy:x≠y) (ij:i≠j)
    (hi:F.Solid (i,x)) (hk:F.Solid (k,y)) (e:F.e (i,x)=F.e (k,y))
    (s:F.S (i,x,u)=F.S (j,x,v)) :
    i≠k ∧ j≠k ∧ F.Outward (i,x) (j,x) (i,y) ∧ F.Outward (j,x) (i,x) (j,y) ∧
    F.Outward (j,x) (k,y) (j,y) := by
  obtain ⟨d,l,H,h,_⟩:=F.corridor odd hi ij
  have E (w z):F.h (k,y,w) ≡ F.h (i,x,z) [ZMOD (q^d:ℕ)] :=
    baseEq l.le ((ZMod.intCast_eq_intCast_iff _ _ _).mp
      ((hk w).trans (e.symm.trans (hi z).symm)))
  have P (r:Fin t) (hr:r=i ∨ r=j) : ∀ w,¬ F.h (r,y,w) ≡ F.h (i,x,u) [ZMOD (q^d:ℕ)] := by
    refine F.avoid (u:=u) (v:=v) odd hk l (H u v).symm (E 0 u) (h u v).symm ?_
    intro w L
    have X:=F.ok (i,x,u) (j,x,v) (r,y,w) (by simp [ij]) (by simp [xy]) (by simp [xy])
      (twin s) L
    exact hr.elim (fun a=>X.2.1 a.symm) (fun a=>X.2.2 a.symm)
  have C:=P i (.inl rfl)
  have D:=P j (.inr rfl)
  have J (m):=H u m
  have I (m):=(H m v).trans (H u v).symm
  refine ⟨fun a=>C 0 (a.symm ▸ E 0 u),fun a=>D 0 (a.symm ▸ E 0 u),?_,?_,?_⟩
  · intro a b
    exact chase (H a a).symm (fun W=>C b (W.trans (I a)))
  · intro a b
    exact chase (H a a) (fun W=>D b (W.trans (J a).symm))
  intro a b
  exact chase ((E a u).trans (J a)) (fun W=>D b (W.trans (J a).symm))

#print axioms Board.protect

end Torus.Duplex.Ridge
