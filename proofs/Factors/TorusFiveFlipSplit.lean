import TorusFiveFlipLast
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)
variable {u:ℕ}

def UniformAt (a t u:ℕ) (z:ℕ→ℤ) :=
  ∀ x<2^(a+1),load (a+1) t bit z x=u

theorem UniformAt.both (cost:UniformAt a t u z) (lt:u<2^a)
    (v:Tint 2 (a+1) t z f) (lip:Lip 2 z) (m:Moves 2 (a+1) f)
    (i:ZMod 2) : Moves 2 a (f ∘ put i) := by
  by_contra no
  obtain ⟨A,fix⟩ := bit_solid no
  have all (x:ℕ) (hx:x<2^(a+1)) : f x=A := by
    obtain ⟨l,y,hy,rfl⟩ := breakdown hx
    by_cases li:l=i
    · subst l;exact fix _ hy
    by_contra e
    have d := cost _ (put_lt l hy)
    rw [load_step lip,v.cross_group (Ne.symm li) hy rfl (Ne.symm e),fix.size] at d
    omega
  obtain ⟨_,hx,_,hy,ne⟩ := m
  exact ne ((all _ hx).trans (all _ hy).symm)

theorem OneClass.opposite_cost (c:OneClass a (t+1) (f ∘ put i) A)
    (h:Feasible 2 (a+1+t+1+1) n z)
    (v:Tint 2 (a+1+t+1+1) (t+1) z f)
    (cost:UniformAt (a+1+t+1) (t+1) u z)
    (lt:u<2^(a+1+t+1)) (li:l≠i) (ba:B≠A) :
    groupSize 2 (a+1+t+1) (f ∘ put l) B=u := by
  by_contra bad
  have g (x:ℕ) (hx:x<2^(a+1+t+1)) (e:(f ∘ put i) x=A) :
      0<load (a+1+t+1) (t+1) bit (child z i) x ∧
        load (a+1+t+1) (t+1) bit (child z i) x<2^(a+t+1) := by
    have d := cost _ (put_lt i hx)
    rw [load_step h.lip,v.cross_group li hx e ba] at d
    have y := (group_bit (f ∘ put l) ba (a+1+t+1))
    have eq : 2^(a+1+t+1)=2*2^(a+t+1) := by rw [pow_succ',show a+1+t=a+t+1 by omega]
    omega
  apply c.excluded ((h.raise_height (Nat.le_succ n)).restrict i) _ (le_refl (t+1))
  · intro x hx ex j tj jt
    rw [Nat.le_antisymm jt tj]
    exact (g x hx ex).2
  · exact fun x hx ex => (g x hx ex).1
  intro u e
  have eq:t=u := by omega
  subst u
  exact v.down h.lip i


theorem Filled.before (h:Filled (a+1) t z) (b:Prefix 2 (a+2) (t+1) z)
    (lip:Lip 2 z) (i:ZMod 2) : Filled a t (Torus.Tree.child z i) := by
  intro x hx j hj
  have g := h _ (put_lt i hx) j hj
  rw [load_step lip,before_zero b hx hj,pow_succ'] at g
  omega

#print axioms UniformAt.both
#print axioms OneClass.opposite_cost
end Torus.Pencil
