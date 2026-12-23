import TorusFiveArborOrbitRayPackBoost
namespace Torus.Duplex.Pack
open Digits Ovals Mix Finset
open Fill (Scheme B C Sync width fixed mark Tail Quiet live tip colour bits low)
open scoped Classical
variable {a b d c r s m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Bank c} {l:Fin r} {i j k:Node q c r s}



variable (W:West q c r s a) (E:East q c r s b)


theorem West.transfer (W:West q c r s a)
    (L:Flat 2 (2^(a+width q):ℕ) (W.point i) (W.point j) (W.point k))
    (D:i.2.1≠j.2.1) (E:i.2.1=k.2.1) (P:d≤a+width q)
    (H:(W.use (tone i)).val≡(W.use (tone j)).val [MOD 2^d]):
    (W.use (tone k)).val≡(W.use (tone j)).val [MOD 2^d]:=by
  cases d with
  | zero=>rw [pow_zero];exact Nat.modEq_one
  | succ d=>
    have T:=W.propagate L D E (by omega:d<a+width q)
      (H.of_dvd (pow_dvd_pow _ (Nat.le_succ d)))
    exact T.symm.trans H

theorem West.lock (W:West q c r s a)
    (L:Flat 2 (2^(a+width q):ℕ) (W.point i) (W.point j) (W.point k))
    (D:i.2.1≠j.2.1) (E:i.2.1=k.2.1) (H:tone i=tone j):tone i=tone k:=by
  have P:=W.transfer L D E le_rfl (by rw [H])
  rw [H]
  exact W.use.injective (Fin.ext (P.symm.eq_of_lt_of_lt (W.use (tone j)).isLt (W.use (tone k)).isLt))

theorem West.lock_all (W:West q c r s a)
    (L:Flat 2 (2^(a+width q):ℕ) (W.point i) (W.point j) (W.point k))
    (D:i.2.1≠j.2.1) (H:tone i=tone j):tone i=tone k:=by
  rcases bits D k.2.1 with K|K
  · exact W.lock L D K.symm H
  exact H.trans (W.lock (Loom.exchange L.rotate) D.symm K.symm H.symm)

theorem West.shade_rule (W:West q c r s a)
    (L:Flat 2 (2^(a+width q):ℕ) (W.point i) (W.point j) (W.point k))
    (D:i.2.1=j.2.1) (E:i.2.1≠k.2.1) (P:shade (tone i)=some 1)
    (Q:shade (tone j)=some 0):False:=by
  have V:0<width q:=C₀.pos
  have R:=W.propagate (Loom.exchange L) E D (by omega:0<a+width q)
    (by simp [Nat.ModEq];omega)
  change (W.use (tone i)).val%2=(W.use (tone j)).val%2 at R
  rw [W.colour _ _ P,W.colour _ _ Q] at R
  contradiction


theorem West.peers (W:West q c r s a) {f:C q}
    (H:(W.use (tone k)).val≡(W.use (.focus e f)).val [MOD 2^a]):
    ∃z:C q,tone k=.focus e z:=by
  let l:=(W.use (tone k)).val
  have B:l<2^(a+width q):=(W.use (tone k)).isLt
  have U:l/2^a<2^(width q):=by
    rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,←pow_add]
    exact B
  let z:C q:=⟨l/2^a,U⟩
  refine ⟨z,W.use.injective (Fin.ext ?_)⟩
  rw [W.focus]
  rw [W.focus] at H
  have E:l%2^a=W.base e:=by
    simpa [Nat.ModEq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (W.bound e)] using H
  rw [←E]
  exact (Nat.mod_add_div l (2^a)).symm

theorem West.route (W:West q c r s a) (e:Bank c) (u v:C q) (d:ℕ):
    (W.use (.focus e u)).val≡(W.use (.focus e v)).val [MOD 2^(a+d)] ↔
      u.val≡v.val [MOD 2^d]:=by
  rw [W.focus,W.focus,pow_add]
  exact ⟨fun H=>Nat.ModEq.mul_left_cancel' (by positivity) (Nat.ModEq.add_left_cancel' _ H),
    fun H=>(H.mul_left' _).add_left _⟩

theorem guard_of (D:i≠j)
    (L:Flat 2 (2^(a+width q):ℕ) (W.point i) (W.point j) (W.point k))
    (M:Flat q (q^(b+1+1):ℕ) (E.point i) (E.point j) (E.point k)):Guard i j k:=by
  refine ⟨D,E.closed M,E.stem M,E.fine M,W.lock_all L,?_,W.shade_rule L⟩
  intro e x y N I X Y
  have H:=W.transfer L N I (show a≤a+width q by omega) (by
    rw [X,Y,W.focus,W.focus];simp [Nat.ModEq,Nat.add_mul_mod_self_left])
  rw [Y] at H
  obtain ⟨z,Z⟩:=W.peers H
  refine ⟨z,Z,?_⟩
  intro d
  rw [←W.route e x y d.val,←W.route e z y d.val,←X,←Y,←Z]
  exact ⟨W.transfer L N I (by omega),
    W.transfer (Loom.exchange L.rotate.rotate) (by rw [←I];exact N) I.symm (by omega)⟩

theorem game_of (D:i≠j) (N:i≠k) (U:j≠k)
    (L:Flat 2 (2^(a+width q):ℕ) (W.point i) (W.point j) (W.point k))
    (M:Flat q (q^(b+1+1):ℕ) (E.point i) (E.point j) (E.point k)):Game i j k:=
  ⟨guard_of W E D L M,guard_of W E U L.rotate M.rotate,
    guard_of W E N.symm L.rotate.rotate M.rotate.rotate,
    guard_of W E D.symm (Loom.exchange L.rotate) (Loom.exchange M.rotate),
    guard_of W E N (Loom.exchange L) (Loom.exchange M),
    guard_of W E U.symm (Loom.exchange L.rotate.rotate) (Loom.exchange M.rotate.rotate)⟩

end Torus.Duplex.Pack
