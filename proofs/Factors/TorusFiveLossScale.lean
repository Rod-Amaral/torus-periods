import TorusFiveLossTree
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}


variable {A N:ℕ} {Z:ℕ→ℤ}

def SharpAt (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ) :=
  ∃ y<p^a, ∃ j<a, Exact p j ((y:ℤ)-x) ∧ Exact p (j+d) (z y-z x)

def Scale (p a d:ℕ) (z:ℕ→ℤ) :=
  (∀ x<p^a, ∀ y<p^a, ∀ j:ℕ, (p:ℤ)^j∣(y:ℤ)-x → (p:ℤ)^(j+d)∣z y-z x) ∧
  ∀ x<p^a, SharpAt p a d z x

theorem sharp_mul {v:ℤ} (e:Exact p d v) : Exact p (d+1) ((p:ℤ)*v) := by
  have ne := Int.natCast_ne_zero.mpr (prime p).ne_zero
  rw [Exact,pow_succ' _ (d+1),pow_succ' _ d,Int.mul_dvd_mul_iff_left ne,
    Int.mul_dvd_mul_iff_left ne,←pow_succ']
  exact e

theorem Scale.lift (hz:Lip p z) (q:Quiet p a z)
    (v:Scale p a d (Torus.Tree.cut p a z)) : Scale p a (d+1) z := by
  constructor
  · intro x hx y hy j e
    rw [cut_diff hz q hx hy,←Nat.add_assoc,pow_succ']
    exact mul_dvd_mul_left _ (v.1 x hx y hy j e)
  intro x hx
  obtain ⟨y,hy,j,hj,u,w⟩ := v.2 x hx
  refine ⟨y,hy,j,hj,u,?_⟩
  rw [cut_diff hz q hx hy,←Nat.add_assoc]
  exact sharp_mul w

theorem SharpAt.branch (hz:Lip p z) (g:SharpAt p a d (child z i) x) :
    SharpAt p (a+1) d z (put i x) := by
  obtain ⟨y,hy,j,hj,u,w⟩ := g
  refine ⟨_,put_lt i hy,j+1,Nat.succ_lt_succ hj,?_,?_⟩
  · rw [dx];exact sharp_mul u
  rw [dy hz,show j+1+d=j+d+1 by omega]
  exact sharp_mul w

theorem sharp_unit (hz:Lip p z) (act:Active (root p z)) (hx:x<p^(a+1)) :
    SharpAt p (a+1) 0 z x := by
  obtain ⟨i,u,_,rfl⟩ := breakdown hx
  obtain ⟨s,t,ne⟩ := act
  obtain ⟨l,diff⟩ : ∃ l:F,root p z l≠root p z i := by
    by_cases e:root p z s=root p z i
    · exact ⟨t,fun g => ne (e.trans g.symm)⟩
    exact ⟨s,e⟩
  refine ⟨_,put_lt l (Nat.pow_pos (prime p).pos),0,by omega,?_,?_⟩
  · rw [Exact,pow_zero,pow_one,←Int.modEq_iff_dvd (n:=(p:ℤ)),←ZMod.intCast_eq_intCast_iff,
      Int.cast_natCast,Int.cast_natCast,put_cast,put_cast]
    exact ⟨one_dvd _,fun e => diff (congrArg (root p z) e.symm)⟩
  rw [zero_add,Exact,pow_zero,pow_one,←Int.modEq_iff_dvd (n:=(p:ℤ)),←ZMod.intCast_eq_intCast_iff,
    residue hz,residue hz]
  exact ⟨one_dvd _,diff.symm⟩

#print axioms Scale.lift
#print axioms sharp_unit
end Torus.Pencil
