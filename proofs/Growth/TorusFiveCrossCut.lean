import TorusFiveSpinOdd
import TorusFiveCrossRoute
namespace Torus.Transversal
open Finset Strips Stack Chord Mirror.Spin
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point} {i j u:I}

local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "C" => ZMod c

local notation "T" => ZMod 3
local notation "Short" => p+2*(3^(k+2)/p)<4*q
variable {F G H:ZMod p→I} {t:ZMod q}

omit [Fact q.Prime] [Fact p.Prime] in
theorem peel (h:Uniform a (c*b) f) (s:∀i j,low c (f i)=low c (f j)) :
    Uniform a b (TwoRows.cut c ∘ f) := by
  refine ⟨h.1,?_⟩
  intro i j l ij il jl L
  obtain ⟨t,u,x,y,X,Y,U,V⟩:=L
  apply h.2 i j l ij il jl
  refine ⟨t,u,x,(c:ℤ)*y,X,?_,U,?_⟩
  · rw [TwoRows.divide_y ((ZMod.intCast_eq_intCast_iff _ _ _).mp (s j i)),
      mul_left_comm t,Nat.cast_mul]
    exact Int.ModEq.mul_left' Y
  rw [TwoRows.divide_y ((ZMod.intCast_eq_intCast_iff _ _ _).mp (s l i)),
      mul_left_comm u,Nat.cast_mul]
  exact Int.ModEq.mul_left' V

variable (h:Stage 3 (k+2) q p f)
include h

theorem Stage.varies (near:p≤3*q) (cheap:3^(k+1)<3*p) :
    ¬∀i j,low 3 (f i)=low 3 (f j) := by
  intro s
  have H:=h.cap
  rw [show q^2*3^(k+2)*p^2=3*(q^2*3^(k+1)*p^2) by ring] at H
  have w:=peel H s
  have step:3^(k+1)∣3^(k+2):=pow_dvd_pow _ (Nat.le_succ _)
  have cq:=(h.left.of_dvd_right (Nat.mul_dvd_mul_left _ step))
  have cp:(q*3*(q^2*3^(k+1))).Coprime p:=
    h.right.of_dvd (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ step)) (dvd_mul_right _ _)
  have z:=odd_required (Tree.prime 3) (by decide) (Tree.prime q).pos
    (Nat.pow_pos (Tree.prime q).pos (n:=2)) (rigid_prime h.large h.order)
    cp cq (h.size.trans h.order.le) cheap
  have L:=le_tau (Nat.mul_pos (Nat.mul_pos (Tree.prime q).pos (Tree.prime 3).pos)
    (Tree.prime p).pos) w.mass
  have:=z (le_antisymm (tau_bound _ _) L)
  have := h.large
  omega

#print axioms Stage.varies

end
end Torus.Transversal
