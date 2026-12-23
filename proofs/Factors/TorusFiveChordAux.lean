import TorusFiveChordFreeze
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

variable {D:Polynomial (ZMod p)} {A B:Fin b → Polynomial (ZMod p)}

def aux (D:P) (m:ℕ) (A B:Fin b → P) := foldAt A (X^p)+D^m * foldAt B (X^p)

theorem aux_zero (ha:Small A a) (hb:Small B a) (hd:D.natDegree≤4)
    (room:2*a+4<p) (s:b<p) (o:Oblique D) (odd:2*m+1=p) (e:aux D m A B=0) :
    A=0 ∧ B=0 := by
  have g : foldAt A (X^p)=-(D^m*foldAt B (X^p)):=eq_neg_of_add_eq_zero_left e
  have eq:D*foldAt A (X^p)^2=D^p*foldAt B (X^p)^2:=by
    rw [g,neg_sq,mul_pow,←pow_mul,mul_comm m 2,←mul_assoc,←pow_succ',odd]
  have z:A=0:=flat_zero _ s (fun x=>o _ _ _ (frozen_rule ha hb hd room eq x))
  rw [z] at e
  have y:foldAt B (X^p)=0:=by
    have u:foldAt (0:Fin b → P) (X^p)=0:=by simp [foldAt]
    rw [aux,u,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ o.ne)
  exact ⟨z,zero_fold hb (by omega) s y⟩

theorem aux_degree (ha:Small A a) (hb:Small B a) (hd:D.natDegree≤4)
    (odd:2*m+1=p) : (aux D m A B).natDegree ≤ a+(b+2)*p := by
  have x:=ha.bound (X^p)
  have y:=hb.bound (X^p)
  rw [natDegree_X_pow] at x y
  apply natDegree_add_le_of_degree_le
  · nlinarith
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  nlinarith

theorem aux_sub (D:P) (m:ℕ) (A B U V:Fin b→P) :
    aux D m (A-U) (B-V) = aux D m A B-aux D m U V := by
  rw [aux,foldAt_sub,foldAt_sub,aux,aux];ring

#print axioms aux_zero
end
end Torus.Chord
