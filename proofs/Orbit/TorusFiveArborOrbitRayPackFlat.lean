import TorusFiveArborOrbitRayPackEast
namespace Torus.Duplex.Pack
open Digits Ovals Mix Finset
open Fill (Scheme B C Sync width fixed mark Tail Quiet live tip colour bits low)
open scoped Classical
variable {a b d c r s m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Bank c} {l:Fin r} {i j k:Node q c r s}



variable (E:East q c r s b)

noncomputable def East.point (i:Node q c r s):Point:=pack q (b+1) ((ZMod.finEquiv q).symm i.2.2) (E.slot (site i)) (value i).val

noncomputable def East.tail (i:Node q c r s):ℕ:=(E.high (site i)).val+q*(value i).val

theorem East.low_form (E:East q c r s b) (i:Node q c r s):
    E.point i=pack q b ((ZMod.finEquiv q).symm i.2.2) (E.low (site i)) (E.tail i):=by
  simp only [East.point,East.slot,East.tail,pack,Nat.cast_add,Nat.cast_mul,pow_succ]
  congr 1
  ring

theorem East.stem (E:East q c r s b)
    (L:Flat q (q^(b+1+1):ℕ) (E.point i) (E.point j) (E.point k))
    (e:Bank c) (I:area (site i)=some e) (J:area (site j)=some e)
    (D:i.2.2≠j.2.2):area (site k)=some e:=by
  rw [E.zone] at I J ⊢
  have C:E.low (site i)=E.low (site j):=Fin.ext (I.trans J.symm)
  rw [E.low_form,E.low_form,E.low_form,←C] at L
  have H:=code (Fact.out:q.Prime) (by omega) L ((ZMod.finEquiv q).symm.injective.ne D)
  rw [←H,I]

theorem East.closed (E:East q c r s b)
    (L:Flat q (q^(b+1+1):ℕ) (E.point i) (E.point j) (E.point k))
    (S:site i=site j) (D:i.2.2≠j.2.2):site i=site k:=by
  unfold East.point at L
  rw [←S] at L
  exact E.inj (code (Fact.out:q.Prime) (by omega) L ((ZMod.finEquiv q).symm.injective.ne D))

theorem East.fine (E:East q c r s b)
    (L:Flat q (q^(b+1+1):ℕ) (E.point i) (E.point j) (E.point k))
    (S:site i=site j) (T:site i=site k):
    (j.2.2-i.2.2)*(value k-value i)=(value j-value i)*(k.2.2-i.2.2):=by
  unfold East.point at L
  rw [←S,←T] at L
  exact Loom.final_digit L

end Torus.Duplex.Pack
