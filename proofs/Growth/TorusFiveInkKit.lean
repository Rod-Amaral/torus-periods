import TorusFiveInkSite
namespace Torus.Duplex.Gem
open Digits Mix Ovals Finset
variable {a b d n t u v:ℕ}

variable {i j k:Fin 2} {r s w:ℕ} {e:Fin (2^a)}
theorem bits (L:Flat 2 (2^(a+2):ℕ) (pack 2 a i e r) (pack 2 a j e s) (pack 2 a k e w))
    (ne:i≠j) (hr:r<4) (hw:w<4) :
    (r%2=s%2 → r%2=w%2) ∧ (r=s → r=w) := by
  rw [pow_add,Nat.cast_mul] at L
  have H:Flat (2:ℕ) (2^2:ℕ) ((i.val:ℤ),r) ((j.val:ℤ),s) ((k.val:ℤ),w) :=
    shrink (u:=1) (v:=(2^a:ℕ)) one_ne_zero (by positivity)
      (by rw [one_mul]; exact L) (by simp [pack]) (by simp [pack];ring)
      (by simp [pack]) (by simp [pack];ring)
  have dx : ¬(j.val:ℤ) ≡ i.val [ZMOD (2:ℕ)] := by
    intro W
    have d : j.val ≡ i.val [MOD 2] := by exact_mod_cast W
    exact ne (Fin.ext (d.eq_of_lt_of_lt j.isLt i.isLt).symm)
  have use (m:ℕ) (h:m≤2) (c:r ≡ s [MOD 2^m]) : r ≡ w [MOD 2^m] := by
    have G:(s:ℤ) ≡ r [ZMOD (2^m:ℕ)] := by exact_mod_cast c.symm
    have T:(w:ℤ) ≡ r [ZMOD (2^m:ℕ)] :=force Nat.prime_two h H dx G
    exact_mod_cast T.symm
  exact ⟨use 1 (by decide),fun E=>(use 2 le_rfl (by rw [E])).eq_of_lt_of_lt hr hw⟩

structure Kit (t d a b:ℕ) : Prop where
  le : d≤t
  bin : t+4*d≤2^(a+2)
  odd : 2*t-d≤13^b

variable {l m:Fin t} {P Q R:Site}

def special (d:ℕ) (l:Fin t) (P:Site) : Prop := l.val<d ∧ P.2≠0
instance (d:ℕ) (l:Fin t) (P:Site) : Decidable (special d l P) := by unfold special;infer_instance

def Kit.base (W:Kit t d a b) (l:Fin t) (P:Site) : Fin (2^a) :=
  if h:special d l P then
    ⟨l.val,by have H:=W.bin;rw [pow_add] at H;norm_num at H;unfold special at h;omega⟩
  else ⟨d+l.val/4,by have H:=W.bin;rw [pow_add] at H;norm_num at H;omega⟩

def top (d:ℕ) (l:Fin t) (P:Site) := if special d l P then shade P else l.val%4

theorem small (d:ℕ) (l:Fin t) (P:Site) : top d l P<4:=by
  simp only [top,shade,bit13]
  split_ifs <;> omega

def Kit.key (W:Kit t d a b) (l:Fin t) (x:Fin 2) : Fin (13^b) :=
  if l.val<d ∨ x=0 then
    ⟨l.val,by have:=W.le;have:=W.odd;omega⟩
  else ⟨t+l.val-d,by have:=W.le;have:=W.odd;omega⟩

def paint (d:ℕ) (l:Fin t) (P:Site) := if l.val<d then ink P else square P.2
def Kit.west (W:Kit t d a b) (l:Fin t) (P:Site) := pack 2 a P.1 (W.base l P) (top d l P)
def Kit.east (W:Kit t d a b) (l:Fin t) (P:Site) := pack 13 b P.2 (W.key l P.1) (paint d l P)

#print axioms bits

end Torus.Duplex.Gem
