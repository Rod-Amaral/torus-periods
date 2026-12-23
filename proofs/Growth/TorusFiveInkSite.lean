import TorusFiveInkFive
namespace Torus.Duplex.Gem
open Digits Mix Ovals Finset
variable {a b d n t u v:ℕ}

abbrev Site := Fin 2 × Fin 13

def bit13 (i:Site) : ℕ := if i.2.val^6%13=1 then i.1.val else 1-i.1.val
def shade (i:Site) := bit13 i + (if i.2.val≤6 then 0 else 2)
def square (i:Fin 13) := (i.val^2)%13
def ink (i:Site) := if i.1=0 then square i.2 else (12*square i.2)%13

def cond (i j k:Site) :=
  i.1≠j.1 →
    (i.2=0 → j.2=0 → k.2=0) ∧
    (i.2≠0 → j.2≠0 → k.2≠0 ∧
      (shade i%2=shade j%2 → shade i%2=shade k%2) ∧
      (shade i=shade j → shade i=shade k))

def residue (i j k:Fin 13) (r s t:ℕ) :=
  ((j.val:ℤ)-i.val)*(t-r:ℤ) ≡ ((s:ℤ)-r)*((k.val:ℤ)-i.val) [ZMOD 13]

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem tiny : ∀ i j k:Site,i≠j→i≠k→j≠k→
    cond i j k→cond j k i→cond k i j→
    ¬residue i.2 j.2 k.2 (ink i) (ink j) (ink k) := by
  unfold cond residue
  decide +kernel

theorem plain : ∀ i j k:Fin 13,i≠j→i≠k→j≠k→
    ¬residue i j k (square i) (square j) (square k) := by
  unfold residue
  decide +kernel

theorem high {i j k:Fin 13} {e:Fin (13^a)} {r s t:ℕ}
    (L:Flat 13 (13^(a+1):ℕ) (pack 13 a i e r) (pack 13 a j e s) (pack 13 a k e t)) :
    residue i j k r s t := by
  rw [pow_succ,Nat.cast_mul] at L
  have H : Flat (13:ℕ) (13:ℕ) ((i.val:ℤ),r) ((j.val:ℤ),s) ((k.val:ℤ),t) :=
    shrink (u:=1) (v:=(13^a:ℕ)) one_ne_zero (by positivity)
      (by rw [one_mul]; exact L) (by simp [pack]) (by simp [pack];ring)
      (by simp [pack]) (by simp [pack];ring)
  have h := (plane_line (by decide:Nat.Prime 13) _ _ _).mp H.line
  unfold residue
  apply (ZMod.intCast_eq_intCast_iff _ _ 13).mp
  simpa only [Int.cast_sub,Int.cast_mul] using h

#print axioms tiny

end Torus.Duplex.Gem
