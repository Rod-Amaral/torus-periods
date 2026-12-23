import TorusFiveArborFourCells
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Trio
variable {A n:ℕ} {s:K}

def TwoBranches (A:ℕ) (z:ℕ→ℤ):Prop:=
  ∃i l:K,l≠i ∧ ∃v:ℤ,∀s:K,s=i ∨ s=l → ∀x<3^A,z (put s x)≡v [ZMOD (3:ℤ)^3]

theorem manyRows (ha:0<A) (H:Feasible 3 (A+3) (heightIndex 3 (A+1)+4) z)
    (price:heightIndex 3 (A+1)+2≤heightIndex 3 (A+2))
    (flat:¬Active (root 3 z)) (V:Varies z i) (li:l≠i) (W:Varies z l):
    FourCells (A+1) z:=by
  obtain ⟨j,k,kj,E⟩:=(H.restrict i).duplicate (by decide)
  obtain ⟨t,u,ut,F⟩:=(H.restrict l).duplicate (by decide)
  obtain ⟨s,si,sl⟩:=Trio.other li
  by_cases U:Varies z s
  · obtain ⟨v,w,wv,G⟩:=(H.restrict s).duplicate (by decide)
    rcases repeatedTwice H flat li si sl ut F wv G j with D|D|D
    · exact twoPairs ha H flat V li W kj E ut F D
    · exact twoPairs ha H flat V si U kj E wv G D
    exact twoPairs ha H flat W sl U ut F wv G D
  have tight:heightIndex 3 (A+1)+3≤heightIndex 3 (A+2)+1:=by omega
  have X:=fixedColor (by omega:0<A+1) H tight flat U si.symm kj E 0
  have Y:=fixedColor (by omega:0<A+1) H tight flat U sl.symm ut F 0
  exact twoPairs ha H flat V li W kj E ut F (X.trans Y.symm)

/-- The next case after a two-step equality has only three possible concentration patterns. -/
theorem threeShapes {B D:ℕ} (u:B=A+1) (v:D=A+2) (ha:0<A)
    (H:Feasible 3 (A+3) n z) (fit:n=heightIndex 3 B+4)
    (price:heightIndex 3 B+2≤heightIndex 3 D):
    TwoBranches D z ∨ EightCells B z ∨ FourCells B z:=by
  subst B D n
  by_cases flat:Active (root 3 z)
  · exact .inl (twinActive rfl rfl ha (by decide) H flat rfl price)
  right
  have tight:heightIndex 3 (A+1)+3≤heightIndex 3 (A+2)+1:=by omega
  by_cases live:∃i:K,Varies z i
  · obtain ⟨i,V⟩:=live
    by_cases two:∃l:K,l≠i ∧ Varies z l
    · obtain ⟨l,li,W⟩:=two
      exact .inr (manyRows ha H price flat V li W)
    exact .inl (isolatedRow (by omega:0<A+1) H tight flat
      (i:=i) (fun l li W=>two ⟨l,li,W⟩))
  exact .inl (isolatedRow (by omega:0<A+1) H tight flat
    (i:=0) (fun l _ W=>live ⟨l,W⟩))

theorem shapes729 (H:Feasible 3 6 14 z):
    TwoBranches 5 z ∨ EightCells 4 z ∨ FourCells 4 z:=
  threeShapes (A:=3) rfl rfl (by decide) H fit729 price729

#print axioms manyRows
#print axioms threeShapes
#print axioms shapes729

end Torus.Pencil.Fuse.Arbor
