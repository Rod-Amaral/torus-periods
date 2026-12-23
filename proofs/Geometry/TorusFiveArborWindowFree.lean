import TorusFiveArborWindowMove
namespace Torus.Branch
open Finset
open scoped Classical
variable {p a b k h r m n:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι:Type} {X Y Z:ι→ℤ} {V:Finset ι} {E:ι→ι→ι→Prop} {i j l:ι}

namespace Colors
local notation "F" => ZMod p
variable {c f g:ι→ZMod p} {W:Finset ι}

def Uniform (V:Finset ι) (c:ι→F):Prop:=
  ∃r,∀i∈V,c i=r

def Movable (E:ι→ι→ι→Prop) (V:Finset ι) (c:ι→F):Prop:=
  ∃f:ι→F,Family E V c f ∧ ¬Uniform V f

def Hereditary (E:ι→ι→ι→Prop) (V:Finset ι) (c:ι→F):Prop:=
  ∀W⊆V,¬Leaves E W → Movable E W c

theorem need (H:Fits p E X V b) (A:¬Leaves E V):Movable E V (digit p X):=by
  induction b with
  | zero=>obtain ⟨_,L⟩:=H;exact False.elim (A (zero.mp L))
  | succ b ih=>
    obtain ⟨f,T,L⟩:=step.mp H
    by_cases Q:Uniform V f
    · obtain ⟨r,R⟩:=Q
      exact ih (down (L r) (fun i h=>mem_filter.mpr ⟨h,R _ h⟩))
    exact ⟨f,T,Q⟩

theorem inherited (H:Fits p E X V b):Hereditary E V (digit p X):=
  fun _ S A=>need (down H S) A

omit [Fact p.Prime] in
theorem smaller (H:¬Uniform V c) (r:F):(part V c r).card<V.card:=by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h=>H ⟨r,?_⟩⟩
  exact fun _ u=>(mem_filter.mp (h u)).2

theorem proper (H:Hereditary E V c):Proper E V c:=by
  intro i I j J l K A
  obtain ⟨f,T,_⟩:=H V (Subset.refl _) (fun L=>L i I j J l K A)
  simpa using T 0 i I j J l K A

theorem finite (H:Hereditary E V (digit p X)) (le:V.card≤b+1):
    Fits p E X V b:=by
  induction b generalizing V with
  | zero=>
    apply blank
    intro i I j J l K A
    have B:=card_le_one.mp le
    exact proper H _ I _ J _ K A ⟨congrArg _ (B _ J _ I),congrArg _ (B _ K _ I)⟩
  | succ b ih=>
    by_cases A:Leaves E V
    · exact blank A X _
    obtain ⟨f,T,G⟩:=H V (Subset.refl _) A
    apply lift T
    intro r
    have W:part V f r⊆V:=filter_subset _ _
    apply ih (V:=part V f r)
    · exact fun v h=>H v (h.trans W)
    have:=smaller G r
    omega

theorem exists_height :
    (∃b,Fits p E X V b) ↔ Hereditary E V (digit p X):=
  ⟨fun ⟨_,H⟩=>inherited H,fun H=>⟨V.card-1,finite H (by omega)⟩⟩

theorem first_choice (H:Fits p E X V b) (T:Family E V (digit p X) f):
    ∃Y,Safe p 1 (b+1) X Y E V ∧ ∀i∈V,digit p Y i=f i:=by
  let Z:=values f
  have B:digit p Z=f:=by funext i;simp [digit,Z,values]
  have Q (r:F):Fits p E X (part V f r) b:=down H (filter_subset _ _)
  choose W L using Q
  have D (r:F):Same p 0 (child p V Z r) (tail p Z) (W r):=by intro i hi;simp [Int.ModEq]
  have R:=close D
  refine ⟨pack p Z W,Branch.split.mpr ⟨?_,?_⟩,?_⟩
  · exact (crossed (X:=X) (Y:=Z) (by rwa [B])).transfer (by decide) R
  · intro r
    rw [←R.branch_eq (by decide) r]
    have G:Safe p 1 b X (W r) E (child p V Z r):=by rw [child,B];exact L r
    apply G.transfer
    intro i hi
    rw [pack_tail hi]
  intro i hi
  rw [←B]
  apply Eq.symm
  unfold digit
  rw [ZMod.intCast_eq_intCast_iff]
  simpa using R i hi

#print axioms exists_height
#print axioms first_choice

end Colors

end Torus.Branch
