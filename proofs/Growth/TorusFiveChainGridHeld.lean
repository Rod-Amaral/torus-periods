import TorusFiveChainGridOrder
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

variable (B:Board) {small:Bool} {d:ℤ} {s l:List I23} {w m p:ℕ} {i j:I23}

inductive Agenda (B:Board) (small:Bool) (d:ℤ) :
    List (ℕ×ℕ)→List I23→Prop where
  | nil : Agenda B small d [] []
  | cons {i:I23} {l:List I23} {m p:ℕ} {xs:List (ℕ×ℕ)}
    (h:B.Live small d i) (a:B.Go i p) (e:m.testBit (B.key i)=true)
    (fresh:i∉l) (order:∀j∈l,m.testBit (B.key j)=false ∨ B.key j<B.key i)
    (odd:∀j∈B.band 1,m.testBit (B.key j)=false)
    (tail:Agenda B small d xs l) : Agenda B small d ((m,p)::xs) (i::l)

inductive Seeds (B:Board) (small:Bool) (d:ℤ) (l:List I23) :
    List (ℕ×ℕ)→List I23→Prop where
  | nil : Seeds B small d l [] l
  | cons {i:I23} {v:List I23} {p:ℕ} {xs:List (ℕ×ℕ)}
    (h:B.Live small d i) (a:B.Go i p) (fresh:i∉v)
    (tail:Seeds B small d l xs v) : Seeds B small d l ((B.key i,p)::xs) (i::v)

structure Held (B:Board) (small:Bool) (d:ℤ) (l s:List I23) (w:ℕ) : Prop where
  stored : B.Stored small d s
  fresh : ∀j∈l,j∉s
  openSet : ∀j∈l,w.testBit (B.key j)=true
  odd : ∀j∈B.band 1,w.testBit (B.key j)=true

variable {B:Board}

theorem Held.advance (a:Held B small d (i::l) s w) (stage:B.Stage small)
    (live:B.Live small d i) (go:B.Go i p) (fresh:i∉l)
    {b:ℕ} (valid:∀j∈l,b.testBit (B.key j)=true)
    (op:∀j∈B.band 1,b.testBit (B.key j)=true) :
    Held B small d l (i::s) (freeSet small p (s.map B.key) (B.key i) b):=by
  have g:=a.fresh i List.mem_cons_self
  constructor
  · exact B.wider a.stored live
  · intro j hj
    have e:=a.fresh j (List.mem_cons_of_mem _ hj)
    exact fun z=> (List.mem_cons.mp z).elim (fun h=>fresh (h ▸ hj)) e
  · intro j hj
    exact B.safe stage a.stored live go g (a.fresh j (List.mem_cons_of_mem _ hj))
      (by rintro rfl;contradiction) (valid j hj)
  intro j hj
  have y:=(B.band_mem 1 j).mp hj
  have z:B.y i%2=0:=live.1
  apply B.safe stage a.stored live go g _ _ (op j hj)
  · intro u;have t:=(a.stored j u).1;omega
  · rintro rfl;omega

theorem Held.init (B:Board) (small:Bool) (d:ℤ) (l:List I23) :
    Held B small d l [] fullBits:=by
  exact ⟨by simp [Board.Stored],by simp,fun j _=>B.initial j,fun j _=>B.initial j⟩

#print axioms Held.advance
end

end Torus.Chain
