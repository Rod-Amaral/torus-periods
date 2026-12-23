import TorusFiveArborWindowScale
namespace Torus.Branch
open Finset
open scoped Classical
variable {p a b k h r m n:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι:Type} {X Y Z:ι→ℤ} {V:Finset ι} {E:ι→ι→ι→Prop} {i j l:ι}

def Safe (p a b:ℕ) (X Y:ι→ℤ) (E:ι→ι→ι→Prop) (V:Finset ι):Prop:=
  ∀i∈V,∀j∈V,∀l∈V,E i j l →
    ¬Line (p^a) (p^b) (X i,Y i) (X j,Y j) (X l,Y l)

def Leaves (E:ι→ι→ι→Prop) (V:Finset ι):Prop:=
  ∀i∈V,∀j∈V,∀l∈V,¬E i j l

def child (p:ℕ) (V:Finset ι) (Y:ι→ℤ) (r:ZMod p):Finset ι:=
  V.filter (fun i=>digit p Y i=r)

def Cross (p a b:ℕ) (X Y:ι→ℤ) (E:ι→ι→ι→Prop) (V:Finset ι):Prop:=
  ∀i∈V,∀j∈V,∀l∈V,E i j l → Apart p (Y i) (Y j) (Y l) →
    ¬Line (p^a) (p^(min a b)) (X i,Y i) (X j,Y j) (X l,Y l)

omit [Fact p.Prime] in
theorem zero : Safe p a 0 X Y E V ↔ Leaves E V:=by
  constructor
  · intro H i hi j hj l hl e
    apply H _ hi _ hj _ hl e
    exact ⟨X j-X i,X l-X i,1,0,by simp,by simp [Int.ModEq],by simp,by simp [Int.ModEq]⟩
  exact fun H _ hi _ hj _ hl e=>(H _ hi _ hj _ hl e).elim

omit [Fact p.Prime] in
theorem apart_iff:Apart p (Y i) (Y j) (Y l) ↔
    ¬(digit p Y j=digit p Y i ∧ digit p Y l=digit p Y i):=by
  simp only [Apart,digit,ZMod.intCast_eq_intCast_iff]

theorem split : Safe p a (b+1) X Y E V ↔
    Cross p a (b+1) X Y E V ∧
    ∀r:ZMod p,Safe p a b X (tail p Y) E (child p V Y r):=by
  constructor
  · intro H
    constructor
    · intro i hi j hj l hl T D B
      exact H _ hi _ hj _ hl T ((window D).mpr B)
    intro r i hi j hj l hl T B
    obtain ⟨I,Q⟩:=mem_filter.mp hi
    obtain ⟨J,U⟩:=mem_filter.mp hj
    obtain ⟨K,W⟩:=mem_filter.mp hl
    exact H _ I _ J _ K T ((descend (U.trans Q.symm) (W.trans Q.symm)).mpr B)
  rintro ⟨L,H⟩ i hi j hj l hl T B
  by_cases D:Apart p (Y i) (Y j) (Y l)
  · exact L _ hi _ hj _ hl T D ((window D).mp B)
  rw [apart_iff,not_not] at D
  exact H (digit p Y i) i (mem_filter.mpr ⟨hi,rfl⟩) j (mem_filter.mpr ⟨hj,D.1⟩)
    l (mem_filter.mpr ⟨hl,D.2⟩) T ((descend D.1 D.2).mp B)

#print axioms split

end Torus.Branch
