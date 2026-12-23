import TorusFiveRidgeLimit
import TorusFiveDigitClass
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k:Fin t}
variable [Fact q.Prime]

open Fair (dig baseEq digitEq)

def Sheet (F:Board q a b t) (I:Fin t → ZMod q → ZMod 2) (T:Finset (Fin t)) : Prop :=
  ∀ i j k, i ∈ T → j ∈ T → k ∈ T → ∀ u v w,
  Line 2 (2^a) (loc (I i u) (F.h (i,I i u,u)))
    (loc (I j v) (F.h (j,I j v,v))) (loc (I k w) (F.h (k,I k w,w)))

def SplitPair (q b:ℕ) (f g:ZMod q → ℤ) : Prop :=
  ∃ d<b, (∀ u v, f u ≡ g v [ZMOD (q^d:ℕ)]) ∧
  (∀ u, dig q (q^d) (f u) ≠ dig q (q^d) (g u)) ∧
  (∀ u v, dig q (q^d) (g u) = dig q (q^d) (f v) ∨ dig q (q^d) (g u) = dig q (q^d) (g v)) ∧
  ∀ u v, dig q (q^d) (f u) = dig q (q^d) (f v) ∨
    dig q (q^d) (f u) = dig q (q^d) (g v)

variable {I:Fin t → ZMod q → ZMod 2}

theorem Sheet.split (h:Sheet F I T) (odd:2<q) (hi:i∈T) (hj:j∈T) (ne:i≠j) :
    SplitPair q b (fun u=>F.h (i,I i u,u)) (fun v=>F.h (j,I j v,v)) := by
  let l : Bool → Fin t := fun z => if z then i else j
  have inj : Function.Injective l := by
    intro z r
    cases z <;> cases r <;> simp [l,ne,Ne.symm ne]
  have mem (z) : l z ∈ T := by cases z <;> assumption
  let W (p:Bool × ZMod q) : Ix q t := (l p.1,I (l p.1) p.2,p.2)
  have iw : Function.Injective W := by
    intro m n e
    exact Prod.ext (inj (Prod.mk.inj e).1) (Prod.mk.inj (Prod.mk.inj e).2).2
  let G (p:Bool × ZMod q) := loc p.2 (F.h (W p))
  have C : Cap q (q^(b+1)) G := by
    intro m n r mn mr nr L
    obtain ⟨o,p,s⟩:=F.ok (W m) (W n) (W r) (iw.ne mn) (iw.ne mr) (iw.ne nr)
      (h _ _ _ (mem m.1) (mem n.1) (mem r.1) m.2 n.2 r.2) L
    have H:m.1=n.1 ∨ m.1=r.1 ∨ n.1=r.1:=by
      exact (show ∀ m n r:Bool,m=n ∨ m=r ∨ n=r by decide) m.1 n.1 r.1
    rcases H with H|H|H
    · exact o (congrArg l H)
    · exact p (congrArg l H)
    exact s (congrArg l H)
  have size:Fintype.card (Bool × ZMod q)=2*q:=by simp
  obtain ⟨d,r,s,lt,pre,split,_,_⟩:=(TwoRows.classification odd (by rw [size];omega)).mp C
  have diff (u:ZMod q) : TwoRows.digit q (q^d) (G (true,u)) ≠
      TwoRows.digit q (q^d) (G (false,u)) := by
    intro E
    have X:=split.2.2 _ _ E rfl
    simp at X
  refine ⟨d,by omega,fun u v=>pre (true,u) (false,v),diff,?_,?_⟩
  · intro u v
    change TwoRows.digit q (q^d) (G (false,u)) = TwoRows.digit q (q^d) (G (true,v)) ∨
      TwoRows.digit q (q^d) (G (false,u)) = TwoRows.digit q (q^d) (G (false,v))
    have A:=split.2.1 (false,u)
    have B:=split.2.1 (true,v)
    have C':=split.2.1 (false,v)
    have D:=diff v
    grind only
  intro u v
  change TwoRows.digit q (q^d) (G (true,u)) = TwoRows.digit q (q^d) (G (true,v)) ∨
    TwoRows.digit q (q^d) (G (true,u)) = TwoRows.digit q (q^d) (G (false,v))
  have A:=split.2.1 (true,u)
  have B:=split.2.1 (true,v)
  have C':=split.2.1 (false,v)
  have D:=diff v
  grind only

theorem SplitPair.separate {f g:ZMod q→ℤ} (h:SplitPair q b f g) (u:ZMod q) :
    ¬ f u ≡ g u [ZMOD (q^b:ℕ)] := by
  obtain ⟨d,l,_,n,_⟩:=h
  exact fun e=>n u (digitEq (Fact.out:q.Prime).pos l e)

theorem Sheet.distinct (h:Sheet F I T) (odd:2<q) (hi:i∈T) (hj:j∈T) (ne:i≠j) (u:ZMod q) :
    F.E (i,I i u,u) ≠ F.E (j,I j u,u) := fun e=>
  (h.split odd hi hj ne).separate u ((ZMod.intCast_eq_intCast_iff _ _ _).mp e)

#print axioms Sheet.distinct

end Torus.Duplex.Ridge
