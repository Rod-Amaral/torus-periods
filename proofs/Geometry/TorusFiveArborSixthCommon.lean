import TorusFiveArborSixthClash
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Sixth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

open Fifth

def sameFive (z:ℕ→ℤ) (i:T) (p:ℤ):Prop:=
  ∃j t:T,t≠j ∧ ∀v:T,v=j ∨ v=t → ∀x<3^4,z (pt3 i v x)≡p [ZMOD (3:ℤ)^5]

def FourFive (z:ℕ→ℤ):Prop:=
  ∃i l:T,l≠i ∧ ∃p:ℤ,sameFive z i p ∧ sameFive z l p

theorem sharedFifth (H:Feasible 3 6 14 z) (flat:¬Active (root 3 z))
    (V:Varies z i) (li:l≠i) (U:Varies z l)
    (A:sameFive z i p) (R:sameFive z l q) (E:p≡q [ZMOD (3:ℤ)^4]):
    p≡q [ZMOD (3:ℤ)^5]:=by
  by_contra v
  obtain ⟨r,N,M⟩:=nextMatch li E v
  obtain ⟨j,t,tj,P⟩:=A
  obtain ⟨k,u,uk,Q⟩:=R
  have B:=H.restrict i
  have F (a:T) (e:a=j ∨ a=t):
      Sheet (child z i) (child z i (put j 0)) a r:=by
    refine ⟨⟨⟨B.lip,no_second B.lip B.free V a,entryQuiet (a:=3) (n:=11) H flat V li U a⟩,B⟩,
      N,?_,?_⟩
    · intro x hx
      exact dropOne (d:=4) H ((P a e x hx).trans (P j (.inl rfl) 0 (by decide)).symm)
    intro x hx
    apply hold4 H li uk N _ (put_lt a hx)
    intro b f y hy
    exact M _ _ _ _ (P a e x hx) (Q b f y hy)
  exact (F j (.inl rfl)).impossible (F t (.inr rfl)) tj

theorem common (H:Feasible 3 6 14 z) (K:FourVary z):FourFive z:=by
  obtain ⟨flat,i,l,N,V,U,p,A,R⟩:=K
  obtain ⟨j,t,tj,P,F⟩:=allSame H flat V N U A R
  obtain ⟨k,u,uk,Q,G⟩:=allSame H flat U N.symm V R A
  have W:sameFive z i (z (pt3 i j 0)):=⟨j,t,tj,F⟩
  have C:=sharedFifth H flat V N U W (q:=z (pt3 l k 0)) ⟨k,u,uk,G⟩ (P.trans Q.symm)
  exact ⟨i,l,N,_,W,k,u,uk,fun m e x hx=>(G m e x hx).trans C.symm⟩

/-- All four cells now have the same fifth digit, even across the two rows. -/
theorem common729 (H:Feasible 3 6 14 z):
    TwoBranches 5 z ∨ EightCells 4 z ∨ FourFive z:=by
  rcases live729 H with K|K|K
  · exact .inl K
  · exact .inr (.inl K)
  exact .inr (.inr (common H K))

#print axioms sharedFifth
#print axioms common729

end Sixth

end Torus.Pencil.Trio.Reach
