import TorusFiveCosetLayer
namespace Torus.Dyadic
open Pencil Torus.Tree Digits
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {i l q:ZMod 2}

abbrev Word (a:ℕ) := Slot a → ZMod (2^(2*a-1))

def word (P:Layers a) : Word a := fun i=> (raw P i).2

def IsWord (w:Word a) := ∃ P:Layers a, word P=w

theorem raw_lin (P Q R:Layers (a+2)) :
    IsWord (word P+word Q-word R) := by
  choose f h using fun i=>lin (P i) (Q i) (R i) 0
  refine ⟨f,?_⟩
  funext i
  simp only [word,Pi.sub_apply,Pi.add_apply,←Int.cast_add,←Int.cast_sub,
    ZMod.intCast_eq_intCast_iff,raw_y]
  rw [Nat.cast_pow,Nat.cast_ofNat,show 2*(a+2)-1=(2*(a+2)-2)+1 by omega,pow_succ']
  have eq:=h i.1 i.2.val
  rw [add_zero] at eq
  have E: (2:ℤ)*(f i.1).z i.2.val≡2*((P i.1).z i.2.val+(Q i.1).z i.2.val-
      (R i.1).z i.2.val) [ZMOD 2*2^(2*(a+2)-2)] := eq.mul_left'
  refine (E.add_left _).trans ?_
  apply congrArg (fun x:ℤ=>x%(2*2^(2*(a+2)-2)))
  ring

theorem IsWord.join {u v w:Word (a+2)} (h:IsWord u) (g:IsWord v) (r:IsWord w) :
    IsWord (u+v-w):=by
  obtain ⟨P,rfl⟩:=h
  obtain ⟨Q,rfl⟩:=g
  obtain ⟨R,rfl⟩:=r
  exact raw_lin P Q R

def shifts (a:ℕ) : AddSubgroup (Word (a+2)) where
  carrier := {d|∀ w, IsWord w→IsWord (w+d)}
  zero_mem' := by intro w h;simpa using h
  add_mem' := by
    intro x y X Y w h
    rw [←add_assoc]
    exact Y _ (X _ h)
  neg_mem' := by
    intro x X w h
    have e:=h.join h (X w h)
    convert e using 1
    abel

theorem coset {w:Word (a+2)} (h:IsWord w) (v:Word (a+2)) :
    IsWord v ↔ v-w∈shifts a:=by
  constructor
  · intro g u r
    rw [←add_sub_assoc]
    exact r.join g h
  intro u
  simpa using u w h

#print axioms raw_lin
#print axioms coset
end Torus.Dyadic
