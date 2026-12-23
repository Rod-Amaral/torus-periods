import TorusFiveArborOrbitRayLoomEast
namespace Torus.Duplex.Loom
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node q c r}

variable {s t₁:Site q c r} {o:Out q c r} {d₀ d₁:Tail q}


variable (E:East q c r b)

def East.point (i:Node q c r):Point:=pack q (b+1) ((ZMod.finEquiv q).symm i.2.2) (E.slot (site i)) (value i).val

def East.tail (i:Node q c r):ℕ:=(E.high (site i)).val+q*(value i).val

theorem East.low_form (E:East q c r b) (i:Node q c r):
    E.point i=pack q b ((ZMod.finEquiv q).symm i.2.2) (E.low (site i)) (E.tail i):=by
  simp only [East.point,East.slot,East.tail,pack,Nat.cast_add,Nat.cast_mul,pow_succ]
  congr 1
  ring

theorem East.stem (E:East q c r b)
    (L:Flat q (q^(b+1+1):ℕ) (E.point i) (E.point j) (E.point k))
    (e:Fin c) (I:area (site i)=some e) (J:area (site j)=some e)
    (D:i.2.2≠j.2.2):area (site k)=some e:=by
  rw [E.zone] at I J ⊢
  have C:E.low (site i)=E.low (site j):=Fin.ext (I.trans J.symm)
  rw [E.low_form,E.low_form,E.low_form,←C] at L
  have H:=code (Fact.out:q.Prime) (by omega) L ((ZMod.finEquiv q).symm.injective.ne D)
  rw [←H,I]

theorem East.closed (E:East q c r b)
    (L:Flat q (q^(b+1+1):ℕ) (E.point i) (E.point j) (E.point k))
    (S:site i=site j) (D:i.2.2≠j.2.2):site i=site k:=by
  unfold East.point at L
  rw [←S] at L
  exact E.inj (code (Fact.out:q.Prime) (by omega) L ((ZMod.finEquiv q).symm.injective.ne D))

omit [Scheme q] in
theorem final_digit {m:ℕ} {u v w s t z:ZMod q} {e:Fin (q^m)}
    (L:Flat q (q^(m+1):ℕ) (pack q m ((ZMod.finEquiv q).symm u) e s.val) (pack q m ((ZMod.finEquiv q).symm v) e t.val)
      (pack q m ((ZMod.finEquiv q).symm w) e z.val)):
    (v-u)*(z-s)=(t-s)*(w-u):=by
  have :=(Fact.out:q.Prime).pos
  rw [pow_succ,Nat.cast_mul] at L
  have E (x:ZMod q):((ZMod.finEquiv q).symm x).val=x.val:=by
    cases q with
    | zero=>omega
    | succ n=>rfl
  have H : Flat (q:ℕ) (q:ℕ) ((u.val:ℤ),s.val) ((v.val:ℤ),t.val) ((w.val:ℤ),z.val) :=
    shrink (u:=1) (v:=(q^m:ℕ)) one_ne_zero (by positivity)
      (by rw [one_mul]; exact L) (by simp [pack,E]) (by simp [pack];ring)
      (by simp [pack,E]) (by simp [pack];ring)
  have h := (plane_line (Fact.out:q.Prime) _ _ _).mp H.line
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using h

theorem East.fine (E:East q c r b)
    (L:Flat q (q^(b+1+1):ℕ) (E.point i) (E.point j) (E.point k))
    (S:site i=site j) (T:site i=site k):
    (j.2.2-i.2.2)*(value k-value i)=(value j-value i)*(k.2.2-i.2.2):=by
  unfold East.point at L
  rw [←S,←T] at L
  exact final_digit L

end Torus.Duplex.Loom
