import TorusFiveArborPlusBound
namespace Torus.Duplex.Partial
open Digits Ovals Finset
variable {p a b k t n u v w : ℕ}
abbrev Id (u v:ℕ) := Fin u × Fin 3 ⊕ Fin v × Fin 2
abbrev Pre (u w b:ℕ) := (Fin u ⊕ Fin w) ↪ Fin (3^b)
abbrev Slot (v w:ℕ) := Fin v ↪ Fin w × Fin 3

def mark (i:Id u v):Fin u ⊕ Fin v:=i.elim (fun h=>.inl h.1) (fun h=>.inr h.1)
def row (x:Fin 2):Fin 3:=⟨x.val,by omega⟩
def col (i:Id u v):Fin 3:=i.elim Prod.snd (fun h=>row h.2)
def first (g:Slot v w) (i:Id u v):Fin u ⊕ Fin w:=
  i.elim (fun h=>.inl h.1) (fun h=>.inr (g h.1).1)
def last (g:Slot v w) (i:Id u v):Fin 3:=
  i.elim (fun h=>row (bit h.2)) (fun h=>(g h.1).2)
def ink (e:Pre u w b) (g:Slot v w) (i:Id u v):Point:=
  pack 3 b (col i) (e (first g i)) (last g i).val

variable {i j l:Id u v} {e:Pre u w b} {g:Slot v w}

theorem unique (E:mark i=mark j) (G:col i=col j) : i=j:=by
  rcases i with ⟨x,r⟩|⟨x,r⟩ <;> rcases j with ⟨y,s⟩|⟨y,s⟩ <;>
    simp [mark,col,row] at E G ⊢
  · exact ⟨E,G⟩
  exact ⟨E,Fin.ext G⟩

theorem same (g:Slot v w) (E:mark i=mark j) : first g i=first g j:=by
  rcases i with ⟨x,r⟩|⟨x,r⟩ <;> rcases j with ⟨y,s⟩|⟨y,s⟩ <;>
    simp [mark,first] at E ⊢ <;> rw [E]

theorem test (L:Flat 3 (3^(b+1):ℕ) (ink e g i) (ink e g j) (ink e g l))
    (E:mark i=mark j) (ij:i≠j):
    first g i=first g l ∧
    det3 (col i) (col j) (col l) (last g i).val (last g j).val (last g l).val:=by
  have H:=same g E
  unfold ink at L
  rw [←H] at L
  have M:=code Nat.prime_three (by omega) L (fun G=>ij (unique E G))
  rw [←M] at L
  exact ⟨e.injective M,high L⟩

theorem on_pair : ∀ i j k r s:Fin 3, i≠j → det3 i j k r.val r.val s.val → r=s:=by
  unfold det3
  decide +kernel
end Torus.Duplex.Partial
