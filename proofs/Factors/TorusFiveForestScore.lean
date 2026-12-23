import TorusFiveForestSelect
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d s t k x y:ℕ} {f:ℕ→ZMod p} {A i l r:ZMod p}

def baseline (p a t:ℕ) := (a+1)*(p-1)*p^(a+1+t)+t*(p-1)*p^(a+t)
def Wins (p a s t:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p) (A:ZMod p) (x:ℕ) :=
  x<p^(a+1+t+1) ∧ f x=A ∧ Reserve p (a+1+t) (a+1) s z x ∧
  baseline p a t + groupSize p (a+1+t+1) f A ≤
    massAbove p (a+1) s (a+1+t+1) z x + p^(a+1+t)

theorem baseline_succ (p a t:ℕ) :
    baseline p a (t+1)+p^(a+1+t) = p*baseline p a t+p^(a+1+t+1) := by
  cases p with
  | zero => simp [baseline]
  | succ p =>
    unfold baseline
    rw [Nat.add_sub_cancel]
    simp only [←Nat.add_assoc,Nat.add_right_comm a 1 t,Nat.add_right_comm a 1 (t+1)]
    ring

theorem Wins.lift (g:Wins p a s t (child z i) (f ∘ put i) A x)
    (h:Feasible p (a+1+t+1+1) n z) (u:Linked p (a+1+t+1+1) s z f A)
    (large:p^(a+1+t)≤groupSize p (a+1+t+1) (f ∘ put i) A) :
    Wins p a s (t+1) z f A (put i x) := by
  obtain ⟨hx,e,⟨d,hd,r,v⟩,cost⟩ := g
  refine ⟨put_lt i hx,e,⟨d,hd,r,v.branch h⟩,?_⟩
  have B := u.bill (i:=i) h.lip hx e (a+1)
  have pay := Nat.mul_le_mul_left p cost
  have late := Nat.mul_le_mul_left (p-1) large
  rw [Nat.sub_mul,one_mul,Nat.sub_mul,one_mul] at late
  rw [mul_add,mul_add] at pay
  have eq := baseline_succ p a t
  change baseline p a (t+1) + groupSize p (a+1+t+1+1) f A ≤
    massAbove p (a+1) s (a+1+t+1+1) z (put i x) + p^(a+1+t+1)
  have := Nat.le_mul_of_pos_left (groupSize p (a+1+t+1) (f ∘ put i) A) (prime p).pos
  omega

theorem Wins.strict (g:Wins p a s t (child z i) (f ∘ put i) A x)
    (h:Feasible p (a+1+t+1+1) n z) (u:Linked p (a+1+t+1+1) s z f A)
    (large:p^(a+1+t+1)≤groupSize p (a+1+t+1+1) f A)
    (more:baseline p a t<massAbove p (a+1) s (a+1+t+1) (child z i) x) :
    baseline p a (t+1)<massAbove p (a+1) s (a+1+t+1+1) z (put i x) := by
  have B := u.bill (i:=i) h.lip g.1 g.2.1 (a+1)
  have e := g.2.2.2
  have pos := (prime p).two_le
  have inc := Nat.mul_lt_mul_of_pos_left more (show 0<p-1 by omega)
  rw [Nat.sub_mul,one_mul,Nat.sub_mul,one_mul] at inc
  have eq := baseline_succ p a t
  omega

#print axioms Wins.lift
#print axioms Wins.strict
end Torus.Pencil
