import TorusFiveArborOrbitRayTrioBoost
namespace Torus.Duplex.Trio
open Digits Ovals Mix Finset
open Triad (Scheme B C Tail Quiet live tip colour bits low)
open scoped Classical
variable {a b d c r s m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Bank c} {l:Fin r} {i j k:Node q c r s}



variable (W:West q c r s a) (E:East q c r s b)

theorem West.lock (W:West q c r s a)
    (L:Flat 2 (2^(a+2):ℕ) (W.point i) (W.point j) (W.point k))
    (D:i.2.1≠j.2.1) (E:i.2.1=k.2.1)
    (H:(W.use (tone i)).val≡(W.use (tone j)).val [MOD 2^(a+1)]):
    tone i=tone k:=by
  have P:=W.propagate L D E (by omega:a+1<a+2) H
  exact W.use.injective (Fin.ext (P.eq_of_lt_of_lt (W.use (tone i)).isLt (W.use (tone k)).isLt))

theorem West.lock_all (W:West q c r s a)
    (L:Flat 2 (2^(a+2):ℕ) (W.point i) (W.point j) (W.point k))
    (D:i.2.1≠j.2.1) (H:tone i=tone j):tone i=tone k:=by
  rcases bits D k.2.1 with K|K
  · exact W.lock L D K.symm (by rw [H])
  exact H.trans (W.lock (Loom.exchange L.rotate) D.symm K.symm (by rw [H]))

theorem West.shade_rule (W:West q c r s a)
    (L:Flat 2 (2^(a+2):ℕ) (W.point i) (W.point j) (W.point k))
    (D:i.2.1=j.2.1) (E:i.2.1≠k.2.1) (P:shade (tone i)=some 1)
    (Q:shade (tone j)=some 0):False:=by
  have R:=W.propagate (Loom.exchange L) E D (by omega:0<a+2)
    (by simp [Nat.ModEq];omega)
  change (W.use (tone i)).val%2=(W.use (tone j)).val%2 at R
  rw [W.colour _ _ P,W.colour _ _ Q] at R
  contradiction

theorem halves {r m:ℕ} (H:r<m*2):r=r%m ∨ r=r%m+m:=by
  by_cases A:r<m
  · exact .inl (Nat.mod_eq_of_lt A).symm
  right
  rw [Nat.mod_eq_sub_mod (by omega:m≤r),Nat.mod_eq_of_lt (by omega:r-m<m)]
  omega

theorem twins {m i j k:ℕ} (I:i<m*2) (J:j<m*2) (K:k<m*2)
    (H:i≡j [MOD m]) (L:i≡k [MOD m]) (N:i≠j):k=i ∨ k=j:=by
  unfold Nat.ModEq at H L
  have :=halves I
  have :=halves J
  have :=halves K
  omega

theorem mate (x:C):x≠x+2 ∧ x.val%2=(x+2).val%2:=by revert x;decide +kernel

theorem West.peers (W:West q c r s a) {f:C}
    (H:(W.use (.focus e f)).val≡(W.use (tone k)).val [MOD 2^(a+1)]):
    ∃z:C,tone k=.focus e z ∧ f.val%2=z.val%2:=by
  have L (p:Tone q c r s):(W.use p).val<2^(a+1)*2:=by
    rw [←pow_succ]
    exact (W.use p).isLt
  have N:(W.use (.focus e f)).val≠(W.use (.focus e (f+2))).val:=by
    intro E
    exact (mate f).1 (Tone.focus.inj (W.use.injective (Fin.ext E))).2
  rcases twins (L _) (L _) (L _) (W.close e _ _ (mate f).2) H N with E|E
  · exact ⟨f,W.use.injective (Fin.ext E),rfl⟩
  exact ⟨f+2,W.use.injective (Fin.ext E),(mate f).2⟩

theorem guard_of (D:i≠j)
    (L:Flat 2 (2^(a+2):ℕ) (W.point i) (W.point j) (W.point k))
    (M:Flat q (q^(b+1+1):ℕ) (E.point i) (E.point j) (E.point k)):Guard i j k:=by
  refine ⟨D,E.closed M,E.stem M,E.fine M,W.lock_all L,?_,W.shade_rule L⟩
  intro e x y N I X Y
  have H:=W.propagate L N I (by omega:a<a+2) (by rw [X,Y];exact W.link e x y)
  rw [X] at H
  obtain ⟨z,Z,T⟩:=W.peers H
  refine ⟨z,Z,T,?_⟩
  intro E A B
  by_cases V:x.val%2=y.val%2
  · have D:=W.lock L N I (by rw [X,Y];exact W.close e _ _ V)
    rw [X,Z] at D
    exact (Tone.focus.inj D).2
  subst y
  exact (by decide +kernel:∀r s:C,r≠3 → s≠3 → r.val%2=s.val%2 →
    r.val%2≠(0:C).val%2 → r=s) x z A B T V

theorem game_of (D:i≠j) (N:i≠k) (U:j≠k)
    (L:Flat 2 (2^(a+2):ℕ) (W.point i) (W.point j) (W.point k))
    (M:Flat q (q^(b+1+1):ℕ) (E.point i) (E.point j) (E.point k)):Game i j k:=
  ⟨guard_of W E D L M,guard_of W E U L.rotate M.rotate,
    guard_of W E N.symm L.rotate.rotate M.rotate.rotate,
    guard_of W E D.symm (Loom.exchange L.rotate) (Loom.exchange M.rotate),
    guard_of W E N (Loom.exchange L) (Loom.exchange M),
    guard_of W E U.symm (Loom.exchange L.rotate.rotate) (Loom.exchange M.rotate.rotate)⟩

end Torus.Duplex.Trio
