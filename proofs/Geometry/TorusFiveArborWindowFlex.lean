import TorusFiveArborWindowStep
namespace Torus.Branch
open Finset
open scoped Classical
variable {p a b k h r m n:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι:Type} {X Y Z:ι→ℤ} {V:Finset ι} {E:ι→ι→ι→Prop} {i j l:ι}

namespace Two
local notation "B₂" => ZMod 2
variable {c f g:ι→ZMod 2} {W:Finset ι}

def Uniform (V:Finset ι) (c:ι→B₂):Prop:=
  ∃r,∀i∈V,c i=r

def Flexible (E:ι→ι→ι→Prop) (V:Finset ι):Prop:=
  ∃c d:ι→B₂,Proper E V c ∧ Proper E V d ∧ ¬Uniform V (d-c)

def Hereditary (E:ι→ι→ι→Prop) (V:Finset ι):Prop:=
  ∀W⊆V,¬Leaves E W → Flexible E W

theorem need (H:Fits E X V b) (A:¬Leaves E V):
    ∃f:ι→B₂,Proper E V (digit 2 X+f) ∧ ¬Uniform V f:=by
  induction b with
  | zero=>obtain ⟨_,L⟩:=H;exact False.elim (A (zero.mp L))
  | succ b ih=>
    obtain ⟨_,f,T,L⟩:=step.mp H
    by_cases Q:Uniform V f
    · obtain ⟨r,R⟩:=Q
      exact ih (down (L r) (fun i h=>mem_filter.mpr ⟨h,R _ h⟩))
    exact ⟨f,T,Q⟩

theorem inherited (H:Fits E X V b):Hereditary E V:=by
  intro W S A
  have K:=down H S
  obtain ⟨f,B,D⟩:=need K A
  obtain ⟨Y,G⟩:=K
  exact ⟨_,_,side G,B,by rwa [add_sub_cancel_left]⟩

theorem Flexible.fromAny (H:Flexible E V) (c:ι→B₂):
    ∃f:ι→B₂,Proper E V (c+f) ∧ ¬Uniform V f:=by
  obtain ⟨u,v,U,W,N⟩:=H
  by_cases L:Uniform V (u-c)
  · refine ⟨v-c,by rwa [add_sub_cancel],?_⟩
    rintro ⟨r,R⟩
    obtain ⟨s,S⟩:=L
    apply N
    refine ⟨r-s,?_⟩
    intro i hi
    rw [←R i hi,←S i hi]
    simp
  exact ⟨u-c,by rwa [add_sub_cancel],L⟩

theorem smaller (H:¬Uniform V c) (r:B₂):(part V c r).card<V.card:=by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h=>H ⟨r,?_⟩⟩
  exact fun _ u=>(mem_filter.mp (h u)).2

theorem finite (C:Proper E V (digit 2 X)) (H:Hereditary E V) (le:V.card≤b+1):
    Fits E X V b:=by
  induction b generalizing V with
  | zero=>
    apply blank
    intro i I j J l K A
    have B:=card_le_one.mp le
    exact C _ I _ J _ K A ⟨congrArg _ (B _ J _ I),congrArg _ (B _ K _ I)⟩
  | succ b ih=>
    by_cases A:Leaves E V
    · exact blank A X _
    obtain ⟨f,T,G⟩:=(H V (Subset.refl _) A).fromAny (digit 2 X)
    apply lift C T
    intro r
    have W:part V f r⊆V:=filter_subset _ _
    apply ih (V:=part V f r)
    · exact fun _ I _ J _ K=>C _ (W I) _ (W J) _ (W K)
    · exact fun v h=>H v (h.trans W)
    have:=smaller G r
    omega

theorem exists_height :
    (∃b,Fits E X V b) ↔ Proper E V (digit 2 X) ∧ Hereditary E V:=by
  constructor
  · rintro ⟨b,H⟩
    exact ⟨side H.choose_spec,inherited H⟩
  rintro ⟨C,H⟩
  exact ⟨V.card-1,finite C H (by omega)⟩

#print axioms exists_height

end Two

end Torus.Branch
