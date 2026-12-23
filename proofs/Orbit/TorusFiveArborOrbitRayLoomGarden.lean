import TorusFiveArborOrbitRayLoomBoost
namespace Torus.Duplex.Loom
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node q c r}

variable {s t₁:Site q c r} {o:Out q c r} {d₀ d₁:Tail q}


variable (W:West q c r a) (E:East q c r b)

theorem exchange {x y z:Point} {M N:ℤ} (L:Flat M N x y z):Flat M N x z y:=by
  obtain ⟨a,b,c,d,A,B,C,D,H⟩:=L
  exact ⟨c,d,a,b,C,D,A,B,by rw [mul_comm,←H,mul_comm d]⟩

theorem West.lock (W:West q c r a)
    (L:Flat 2 (2^(a+2):ℕ) (W.point i) (W.point j) (W.point k))
    (D:i.2.1≠j.2.1) (E:i.2.1=k.2.1)
    (H:(W.use (tone i)).val≡(W.use (tone j)).val [MOD 2^(a+1)]):
    tone i=tone k:=by
  have P:=W.propagate L D E (by omega:a+1<a+2) H
  exact W.use.injective (Fin.ext (P.eq_of_lt_of_lt (W.use (tone i)).isLt (W.use (tone k)).isLt))

theorem West.lock_all (W:West q c r a)
    (L:Flat 2 (2^(a+2):ℕ) (W.point i) (W.point j) (W.point k))
    (D:i.2.1≠j.2.1) (H:tone i=tone j):tone i=tone k:=by
  rcases bits D k.2.1 with K|K
  · exact W.lock L D K.symm (by rw [H])
  exact H.trans (W.lock (exchange L.rotate) D.symm K.symm (by rw [H]))

theorem West.shade_rule (W:West q c r a)
    (L:Flat 2 (2^(a+2):ℕ) (W.point i) (W.point j) (W.point k))
    (D:i.2.1=j.2.1) (E:i.2.1≠k.2.1) (P:shade (tone i)=some 1)
    (Q:shade (tone j)=some 0):False:=by
  have R:=W.propagate (exchange L) E D (by omega:0<a+2)
    (by simp [Nat.ModEq];omega)
  change (W.use (tone i)).val%2=(W.use (tone j)).val%2 at R
  rw [W.colour _ _ P,W.colour _ _ Q] at R
  contradiction

theorem guard_of (D:i≠j)
    (L:Flat 2 (2^(a+2):ℕ) (W.point i) (W.point j) (W.point k))
    (M:Flat q (q^(b+1+1):ℕ) (E.point i) (E.point j) (E.point k)):Guard i j k:=by
  refine ⟨D,E.closed M,E.stem M,E.fine M,W.lock_all L,?_,W.shade_rule L⟩
  intro e x y N I X Y
  exact W.lock L N I (by rw [X,Y];exact W.link e x y)

theorem game_of (D:i≠j) (N:i≠k) (U:j≠k)
    (L:Flat 2 (2^(a+2):ℕ) (W.point i) (W.point j) (W.point k))
    (M:Flat q (q^(b+1+1):ℕ) (E.point i) (E.point j) (E.point k)):Game i j k:=
  ⟨guard_of W E D L M,guard_of W E U L.rotate M.rotate,
    guard_of W E N.symm L.rotate.rotate M.rotate.rotate,
    guard_of W E D.symm (exchange L.rotate) (exchange M.rotate),
    guard_of W E N (exchange L) (exchange M),
    guard_of W E U.symm (exchange L.rotate.rotate) (exchange M.rotate.rotate)⟩

end Torus.Duplex.Loom
