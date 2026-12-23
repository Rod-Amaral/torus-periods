import TorusFiveArborWindowField
namespace Torus.Branch
open Finset
open scoped Classical
variable {p a b k h r m n:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι:Type} {X Y Z:ι→ℤ} {V:Finset ι} {E:ι→ι→ι→Prop} {i j l:ι}

namespace Colors
local notation "F" => ZMod p
variable {c f g:ι→ZMod p} {W:Finset ι}

def Fits (p:ℕ) (E:ι→ι→ι→Prop) (X:ι→ℤ) (V:Finset ι) (b:ℕ):Prop:=
  ∃Y,Safe p 1 b X Y E V

def part (V:Finset ι) (c:ι→F) (r:F):Finset ι:=V.filter fun i=>c i=r

omit [Fact p.Prime] in
theorem down (H:Fits p E X V b) (h:W⊆V):Fits p E X W b:=by
  obtain ⟨Y,L⟩:=H
  exact ⟨Y,fun _ I _ J _ K=>L _ (h I) _ (h J) _ (h K)⟩

theorem lift (U:Family E V (digit p X) f)
    (L:∀r:F,Fits p E X (part V f r) b):Fits p E X V (b+1):=by
  let Z:=values f
  have B:digit p Z=f:=by
    funext i
    simp [digit,Z,values]
  choose W T using L
  have Q (r:F):Same p 0 (child p V Z r) (tail p Z) (W r):=by
    intro i hi;simp [Int.ModEq]
  have R:=close Q
  refine ⟨pack p Z W,Branch.split.mpr ⟨?_,?_⟩⟩
  · exact (crossed (X:=X) (Y:=Z) (by rwa [B])).transfer (by decide) R
  intro r
  rw [←R.branch_eq (by decide) r]
  have G:Safe p 1 b X (W r) E (child p V Z r):=by rw [child,B];exact T r
  apply G.transfer
  intro i hi
  rw [pack_tail hi]

theorem step : Fits p E X V (b+1) ↔ ∃f:ι→F,Family E V (digit p X) f ∧ ∀r,Fits p E X (part V f r) b:=by
  constructor
  · rintro ⟨Y,H⟩
    exact ⟨digit p Y,family H,fun r=>⟨tail p Y,(Branch.split.mp H).2 r⟩⟩
  rintro ⟨f,U,L⟩
  exact lift U L

omit [Fact p.Prime] in
theorem blank (L:Leaves E V) (X:ι→ℤ) (b:ℕ):Fits p E X V b:=
  ⟨fun _=>0,fun _ i _ j _ k e=>(L _ i _ j _ k e).elim⟩

omit [Fact p.Prime] in
theorem monotone (H:Fits p E X V b) (L:b≤h):Fits p E X V h:=by
  obtain ⟨Y,T⟩:=H
  refine ⟨Y,?_⟩
  rintro i I j J l K A ⟨x,y,u,v,U,W,S,R⟩
  have D:=Int.ofNat_dvd.mpr (pow_dvd_pow p L)
  exact T _ I _ J _ K A ⟨x,y,u,v,U,W.of_dvd D,S,R.of_dvd D⟩


#print axioms step
#print axioms monotone

end Colors

end Torus.Branch
