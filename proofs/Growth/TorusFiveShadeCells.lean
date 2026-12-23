import TorusFiveSpineAll
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d D t x y b:ℕ} {r i j l C B:ZMod p} {A N:ℕ} {Z:ℕ→ℤ} {f:ℕ→ZMod p}


def PartialPrefix (p a d:ℕ) (z:ℕ→ℤ) (f:ℕ→ZMod p) (C:ZMod p) :=
  ∀ x<p^a,f x=C → ∀y<p^a,f y=C → (p:ℤ)^d∣z y-z x

inductive Canopy (p:ℕ) [Fact p.Prime] (C:ZMod p) : ℕ→(ℕ→ZMod p)→Prop where
| base {a:ℕ} {f:ℕ→ZMod p} (s:Solid p (a+1) f C) : Canopy p C (a+1) f
| step {a:ℕ} {f:ℕ→ZMod p} (q:∀i:ZMod p,Majority p (a+1) (f ∘ put i) C)
    (i:ZMod p) (sub:Canopy p C (a+1) (f ∘ put i)) : Canopy p C (a+2) f

def Near (p a:ℕ) (f:ℕ→ZMod p) (C:ZMod p) :=
  2*p*p^a≤2*p*groupSize p a f C+p^a

theorem Near.merge (u:∀i:F,Near p a (f ∘ put i) C) : Near p (a+1) f C := by
  have e : groupSize p (a+1) f C=∑ i:F,groupSize p a (f ∘ put i) C := by
    unfold groupSize
    simp only [card_filter]
    rw [sum_digits];rfl
  have g:=sum_le_sum (s:=univ) (fun i _=>show 2*p*p^a≤2*p*groupSize p a (f ∘ put i) C+p^a from u i)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←e,sum_const,card_univ,ZMod.card,smul_eq_mul,←pow_succ'] at g
  exact g

theorem Near.many (u:Near p a f C) : Majority p a f C := by
  by_contra v
  have m:=Nat.mul_le_mul_left p (le_of_not_gt (show ¬ p^a<2*groupSize p a f C from v))
  rw [mul_left_comm,←mul_assoc] at m
  have l:=Nat.mul_lt_mul_of_pos_right (prime p).one_lt (Nat.pow_pos (prime p).pos (n:=a))
  unfold Near at u
  rw [mul_assoc 2 p (p^a)] at u
  omega

omit [Fact p.Prime] in
theorem large_cell (g:ℕ→F) (w:Majority p a f C) [NeZero p] :
    ∃ c:F,p^a<2*p*((range (p^a)).filter (fun x=>f x=C ∧ g x=c)).card := by
  let V:=fun c:F=>((range (p^a)).filter (fun x=>f x=C ∧ g x=c)).card
  have e:∑c:F,V c=groupSize p a f C:=by
    simp only [V,card_filter]
    rw [sum_comm]
    unfold groupSize
    rw [card_filter]
    apply sum_congr rfl
    intro x _
    by_cases v:f x=C <;> simp [v]
  by_contra! h
  have s:=sum_le_sum (s:=univ) (fun c _=>show 2*p*V c≤p^a from h c)
  rw [←mul_sum,e,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_comm 2 p,mul_assoc] at s
  exact (show p^a<2*groupSize p a f C from w).not_ge (Nat.le_of_mul_le_mul_left s (NeZero.pos _))

#print axioms large_cell

end Torus.Pencil
