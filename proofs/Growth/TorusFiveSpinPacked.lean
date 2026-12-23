import TorusFiveSpinShift
namespace Torus.Mirror
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

theorem packed (S:Finset F) (ne:z≠0) (sm:cost S z≤e) (cheap:∀v∈W,cost S v≤e)
    (wide:p<k*W.card) (pe:0<e) (y:F) : cost S y < k*(4*e) := by
  by_contra! h
  choose x u v using fun i:Fin k=>
    climb S ne sm ((Nat.mul_le_mul_right (4*e) i.isLt.le).trans h)
  let f:Fin k×W→F:=fun a=>x a.1+a.2.val
  have inv (a:Fin k×W) :
      a.1.val*(4*e) ≤ cost S (f a)+e ∧ cost S (f a) ≤ a.1.val*(4*e)+2*e := by
    have r:=cost_add S (x a.1) a.2.val
    have l:=cost_back S (x a.1) a.2.val
    have := cheap _ a.2.property
    have := u a.1
    have := v a.1
    unfold f
    omega
  have sep (a b:Fin k×W) (eq:f a=f b) : a.1.val≤b.1.val:=by
    by_contra! g
    have m:=Nat.mul_le_mul_right (4*e) g
    have s:=(inv a).1
    rw [eq] at s
    have := (inv b).2
    rw [Nat.succ_mul] at m
    omega
  have inj:Function.Injective f:=by
    rintro ⟨i,r⟩ ⟨j,s⟩ eq
    have e:i=j:=Fin.ext (le_antisymm (sep _ _ eq) (sep _ _ eq.symm))
    subst j
    exact Prod.ext rfl (Subtype.ext (add_left_cancel eq))
  have x:=Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,ZMod.card] at x
  exact wide.not_ge x

#print axioms packed
end
end Torus.Mirror
