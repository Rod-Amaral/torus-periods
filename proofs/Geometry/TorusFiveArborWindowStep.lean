import TorusFiveArborWindowTwo
namespace Torus.Branch
open Finset
open scoped Classical
variable {p a b k h r m n:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι:Type} {X Y Z:ι→ℤ} {V:Finset ι} {E:ι→ι→ι→Prop} {i j l:ι}

namespace Two
local notation "B₂" => ZMod 2
variable {c f g:ι→ZMod 2} {W:Finset ι}

def Fits (E:ι→ι→ι→Prop) (X:ι→ℤ) (V:Finset ι) (b:ℕ):Prop:=
  ∃Y,Safe 2 1 b X Y E V

def part (V:Finset ι) (c:ι→B₂) (r:B₂):Finset ι:=V.filter fun i=>c i=r

theorem down (H:Fits E X V b) (h:W⊆V):Fits E X W b:=by
  obtain ⟨Y,L⟩:=H
  exact ⟨Y,fun _ I _ J _ K=>L _ (h I) _ (h J) _ (h K)⟩

theorem lift (C:Proper E V (digit 2 X)) (U:Proper E V (digit 2 X+f))
    (L:∀r:B₂,Fits E X (part V f r) b):Fits E X V (b+1):=by
  let Z:=values f
  have B:digit 2 Z=f:=by
    funext i
    simp [digit,Z,values]
  choose W T using L
  have Q (r:B₂):Same 2 0 (child 2 V Z r) (tail 2 Z) (W r):=by
    intro i hi;simp [Int.ModEq]
  have R:=close Q
  refine ⟨pack 2 Z W,Branch.split.mpr ⟨?_,?_⟩⟩
  · exact (crossed C (Y:=Z) (by rwa [B])).transfer (by decide) R
  intro r
  rw [←R.branch_eq (by decide) r]
  have G:Safe 2 1 b X (W r) E (child 2 V Z r):=by rw [child,B];exact T r
  apply G.transfer
  intro i hi
  rw [pack_tail hi]

theorem step : Fits E X V (b+1) ↔ Proper E V (digit 2 X) ∧
    ∃f:ι→B₂,Proper E V (digit 2 X+f) ∧ ∀r,Fits E X (part V f r) b:=by
  constructor
  · rintro ⟨Y,H⟩
    exact ⟨side H,digit 2 Y,other H,fun r=>⟨tail 2 Y,(Branch.split.mp H).2 r⟩⟩
  rintro ⟨C,f,U,L⟩
  exact lift C U L

theorem blank (L:Leaves E V) (X:ι→ℤ) (b:ℕ):Fits E X V b:=
  ⟨fun _=>0,fun _ i _ j _ k e=>(L _ i _ j _ k e).elim⟩

theorem monotone (H:Fits E X V b) (L:b≤h):Fits E X V h:=by
  obtain ⟨Y,T⟩:=H
  refine ⟨Y,?_⟩
  rintro i I j J l K A ⟨x,y,u,v,U,W,S,R⟩
  have D:=Int.ofNat_dvd.mpr (pow_dvd_pow 2 L)
  exact T _ I _ J _ K A ⟨x,y,u,v,U,W.of_dvd D,S,R.of_dvd D⟩

#print axioms step
#print axioms monotone

end Two

end Torus.Branch
