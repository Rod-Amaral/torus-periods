import TorusFiveCosetCopy
namespace Torus.Paired.Braid
open Finset Tall Shear Torus.Dyadic
open scoped Classical
variable {a p n:ℕ} [Fact p.Prime] (B:Board a p n)

variable {f:Idx (a+1) p→Point}

def Single (d r:ZMod p) (u:ZMod p) : ZMod p := if u=d then r else 0

def Separate (a p:ℕ) [Fact p.Prime] (f:Idx a p→Point) :=
  Admits a p f 0 ∧ ∀ d r, Admits a p f (Single d r)

theorem Fixed.more (h:Fixed (a+1) p f) (s:Separate (a+1) p f)
    (g:ZMod p→ZMod p) (S:Finset (ZMod p)) :
    Admits (a+1) p f (fun u=>if u∈S then g u else 0) := by
  induction S using Finset.induction_on with
  | empty => simp only [notMem_empty,ite_false];exact s.1
  | @insert d S ds ih =>
    obtain ⟨P,U,u⟩:=ih
    obtain ⟨Q,V,v⟩:=s.2 d (g d)
    obtain ⟨R,W,w⟩:=s.1
    refine ⟨_,U.join V W,?_⟩
    intro i hi
    obtain ⟨j,K,D,X⟩:=h.copy i 0
    have e:=w j X
    rw [K] at e
    simp only [Pi.sub_apply,Pi.add_apply,e]
    by_cases label:low p (f i)=d
    · have a:=u j (by simp [D,label,ds,X])
      have b:=v i (by simpa [label,Single] using hi)
      rw [K] at a
      rw [a,b]
      abel
    have a:=u i (by simpa [label] using hi)
    have b:=v j (by simp [Single,D,label,X])
    rw [K] at b
    rw [a,b]
    abel

theorem Fixed.build (h:Fixed (a+1) p f) (s:Separate (a+1) p f) :
    Independent (a+1) p f := by
  apply h.sufficient
  intro g
  simpa using h.more s g univ

#print axioms Fixed.build
end Torus.Paired.Braid
