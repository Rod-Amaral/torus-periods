import TorusFiveSlackCorner
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y h:ℕ} {r i l:ZMod p} {S:Finset (ℕ × ZMod p)}


theorem flat_charge (odd:2<p) (u:Feasible p (a+3) (n+3) z)
    (flat:¬Active (root p z)) (act:∀i:F,Active (root p (child z i))) (hb:1≤b) :
    ∃i j:F,∀x<p^(a+1),p^(a+2)+p^(a+1)+p*(p*waste p (a+1) b (child (child z i) j) x)
      ≤waste p (a+3) b z (put i (put j x)) := by
  let f (i:F) := root p (child z i)
  obtain ⟨i,j,l,t,li,ne,lt⟩:=multRow.crossing odd f act ((u.restrict 0).duplicate odd)
  obtain ⟨v,vj,e⟩:=multRow.twin (lt_of_le_of_lt (show 1≤multRow (f l) t from multRow.pos _ _) lt)
  obtain ⟨s,w⟩:=(u.restrict i).slot (act i) vj e
  obtain ⟨r,nr,alive,dif⟩:=crossing_slope u.lip flat li ne lt
  have q:=no_second (u.restrict i).lip (u.restrict i).free (act i) j
  have q':=forbid_lower u flat nr alive (act i)
  refine ⟨i,j,?_⟩
  intro x hx
  have m:=(w x hx).branch u
  have g:=second_gap u flat nr alive (act i) hx l t
  have le: p^(a+1)≤gap (a+3) 1 r z (put i (put j x)):=
    (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt dif)).trans g
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add m.gap le) _)
    (corner_sum u.lip hb hx nr m.1 q q')

theorem Shortfall.flat (odd:2<p) (u:Feasible p (a+3) (n+3) z)
    (flat:¬Active (root p z)) (act:∀i:F,Active (root p (child z i))) (hb:1≤b)
    (hit:∀i j:F,Shortfall p a b k (child (child z i) j)) :
    Shortfall p (a+2) b (p+1+k) z := by
  obtain ⟨i,j,v⟩:=flat_charge odd u flat act hb
  obtain ⟨x,hx,w⟩:=hit i j
  refine ⟨_,put_lt i (put_lt j hx),?_⟩
  apply le_trans _ (Nat.mul_le_mul_left p (v x hx))
  rw [show (p+1+k)*p^(a+2)=p*(p^(a+2)+p^(a+1)+p*(k*p^a)) by ring]
  exact Nat.mul_le_mul_left p (Nat.add_le_add_left (Nat.mul_le_mul_left p w) _)

#print axioms flat_charge
#print axioms Shortfall.flat

end Torus.Pencil
