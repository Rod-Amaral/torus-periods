import TorusFiveArborOrbitRayTwistEast
namespace Torus.Duplex.Twist
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p:ℕ}

variable {u v w:F} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node c r}

variable {s t₁:Site c r} {o:Out c r} {d₀ d₁:Tail}


variable (E:East c r b)

def East.point (i:Node c r):Point:=pack 17 (b+1) i.2.2 (E.slot (site i)) (value i).val

def East.tail (i:Node c r):ℕ:=(E.high (site i)).val+17*(value i).val

theorem East.low_form (E:East c r b) (i:Node c r):
    E.point i=pack 17 b i.2.2 (E.low (site i)) (E.tail i):=by
  simp only [East.point,East.slot,East.tail,pack,Nat.cast_add,Nat.cast_mul,pow_succ]
  congr 1
  ring

theorem East.stem (E:East c r b)
    (L:Flat 17 (17^(b+1+1):ℕ) (E.point i) (E.point j) (E.point k))
    (e:Fin c) (I:area (site i)=some e) (J:area (site j)=some e)
    (D:i.2.2≠j.2.2):area (site k)=some e:=by
  rw [E.zone] at I J ⊢
  have C:E.low (site i)=E.low (site j):=Fin.ext (I.trans J.symm)
  rw [E.low_form,E.low_form,E.low_form,←C] at L
  have H:=code (by decide:Nat.Prime 17) (by omega) L D
  rw [←H,I]

theorem East.closed (E:East c r b)
    (L:Flat 17 (17^(b+1+1):ℕ) (E.point i) (E.point j) (E.point k))
    (S:site i=site j) (D:i.2.2≠j.2.2):site i=site k:=by
  unfold East.point at L
  rw [←S] at L
  exact E.inj (code (by decide:Nat.Prime 17) (by omega) L D)

theorem final_digit {m:ℕ} {u v w s t z:F} {e:Fin (17^m)}
    (L:Flat 17 (17^(m+1):ℕ) (pack 17 m u e s.val) (pack 17 m v e t.val)
      (pack 17 m w e z.val)):
    (v-u)*(z-s)=(t-s)*(w-u):=by
  rw [pow_succ,Nat.cast_mul] at L
  have H : Flat (17:ℕ) (17:ℕ) ((u.val:ℤ),s.val) ((v.val:ℤ),t.val) ((w.val:ℤ),z.val) :=
    shrink (u:=1) (v:=(17^m:ℕ)) one_ne_zero (by positivity)
      (by rw [one_mul]; exact L) (by simp [pack]) (by simp [pack];ring)
      (by simp [pack]) (by simp [pack];ring)
  have h := (plane_line (by decide:Nat.Prime 17) _ _ _).mp H.line
  have E (i:F):(i.val:ZMod 17)=i:=ZMod.natCast_zmod_val (n:=17) i
  simp only [Int.cast_natCast] at h
  change ((v.val:ZMod 17)-u.val)*(z.val-s.val:ZMod 17)=
    (t.val-s.val:ZMod 17)*(w.val-u.val:ZMod 17) at h
  rw [E,E,E,E,E,E] at h
  exact h

theorem East.fine (E:East c r b)
    (L:Flat 17 (17^(b+1+1):ℕ) (E.point i) (E.point j) (E.point k))
    (S:site i=site j) (T:site i=site k):
    (j.2.2-i.2.2)*(value k-value i)=(value j-value i)*(k.2.2-i.2.2):=by
  unfold East.point at L
  rw [←S,←T] at L
  exact final_digit L

end Torus.Duplex.Twist
