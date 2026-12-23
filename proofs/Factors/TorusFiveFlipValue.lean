import TorusFiveFlipSplit
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)
variable {u:ℕ}

theorem UniformAt.half (cost:UniformAt a t u z) (pos:0<u)
    (b:Prefix 2 (a+1) t z) (lip:Lip 2 z) : 2^a≤2*u := by
  obtain ⟨x,hx,g⟩ := (b.dichotomy lip bit).resolve_left (by
    intro w
    have e : 0<2^(a+1) := by positivity
    have v := cost _ e
    rw [w 0 e] at v
    omega)
  rwa [cost _ hx] at g

theorem UniformAt.value (h:Feasible 2 (a+1+t+1+1) n z)
    (b:Prefix 2 (a+1+t+1+1) (t+1) z)
    (v:Tint 2 (a+1+t+1+1) (t+1) z f)
    (m:Moves 2 (a+1+t+1+1) f)
    (full:Filled (a+1+t+1) t z) (cost:UniformAt (a+1+t+1) (t+1) u z)
    (pos:0<u) (lt:u<2^(a+1+t+1)) :
    u+2^(a+1)=2^(a+1+t+1) ∧ ∃ A,groupSize 2 (a+1+t+1+1) f A=2^(a+2) := by
  have g (i:ZMod 2) : ∃ A,OneClass a (t+1) (f ∘ put i) A :=
    (v.down h.lip i).one_class ((h.raise_height (Nat.le_succ n)).restrict i)
      (b.down h.lip i) (cost.both lt v h.lip m i) (full.before b h.lip i)
  obtain ⟨A,c⟩ := g 0
  obtain ⟨C,e⟩ := g 1
  obtain ⟨B,ba⟩ := exists_ne A
  have pay := c.opposite_cost h v cost lt one_ne_zero ba
  have count := group_bit (f ∘ put bit) ba (a+1+t+1)
  have size : groupSize 2 (a+1+t+1) (f ∘ put bit) A=2^(a+1) := by
    by_cases ca:C=A
    · subst C;exact e.size
    have cb : C=B := (by decide : ∀ a b c:ZMod 2,b≠a → c≠a → c=b) A B C ba ca
    subst C
    have half := cost.half pos b h.lip
    have few : 2*2^(a+1)≤2^(a+1+t+1) := by
      rw [←pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have eb : groupSize 2 (a+1+t+1) (f ∘ put bit) B=2^(a+1) := e.size
    omega
  refine ⟨by omega,A,?_⟩
  have eq : groupSize 2 (a+1+t+1) (f ∘ put (0:ZMod 2)) A=2^(a+1) := c.size
  rw [group_total,two_enum (one_ne_zero:bit≠0),sum_pair zero_ne_one,size,eq,pow_succ' _ (a+1),two_mul]

#print axioms UniformAt.value
end Torus.Pencil
