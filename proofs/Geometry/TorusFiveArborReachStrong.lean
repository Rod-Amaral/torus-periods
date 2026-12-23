import TorusFiveArborReachFour
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

def FourEqual (z:ℕ→ℤ):Prop:=
  ∃i l:T,l≠i ∧ ∃v:ℤ,RowPair 4 z i v ∧ RowPair 4 z l v

def FourVary (z:ℕ→ℤ):Prop:=
  ¬Active (root 3 z) ∧ ∃i l:T,l≠i ∧ Varies z i ∧ Varies z l ∧
  ∃v:ℤ,RowPair 4 z i v ∧ RowPair 4 z l v

theorem samePair (H:Feasible 3 6 14 z) (flat:¬Active (root 3 z))
    (V:Varies z i) (li:l≠i) (U:Varies z l)
    (A:RowPair 4 z i p) (R:RowPair 4 z l q) (E:p≡q [ZMOD (3:ℤ)^3]):
    FourVary z:=by
  have K:=fourth729 H flat V li U A R E
  obtain ⟨j,k,kj,W⟩:=R
  exact ⟨flat,i,l,li,V,U,p,A,j,k,kj,fun t e x hx=>(W t e x hx).trans K.symm⟩

theorem paired {A B:ℕ} (u:B=A+1) (ha:0<A) (H:Feasible 3 (A+3) n z)
    (fit:n=heightIndex 3 B+4) (flat:¬Active (root 3 z)) (V:Varies z i)
    (li:l≠i) (W:Varies z l) (kj:k≠j) (E:color z i k=color z i j) (ut:t≠s)
    (F:color z l t=color z l s) (G:color z i j=color z l s):
    ∃p q:ℤ,RowPair B z i p ∧ RowPair B z l q ∧ p≡q [ZMOD (3:ℤ)^3]:=by
  subst B n
  have K0:=put_lt s (Nat.pow_pos (by decide:0<3) (n:=A+1))
  exact ⟨_,_,onePair ha H flat V li W kj E.symm,onePair ha H flat W li.symm V ut F.symm,
    entryShare ha H flat V li W li K0 (entryTwo H.lip flat G)⟩

theorem packed {A B D:ℕ} (u:B=A+1) (v:D=A+2) (ha:0<A) (H:Feasible 3 (A+3) n z)
    (fit:n=heightIndex 3 B+4) (price:heightIndex 3 B+2≤heightIndex 3 D)
    (flat:¬Active (root 3 z)) (V:Varies z i) (li:l≠i) (W:Varies z l):FourCells B z:=by
  subst B D n
  exact manyRows ha H price flat V li W

theorem fixedT {A B:ℕ} (u:B=A+1) (ha:0<A) (H:Feasible 3 (A+2) (n+1) z)
    (fit:n≤heightIndex 3 B+1) (flat:¬Active (root 3 z))
    (v:¬Varies z i) (li:l≠i) (ut:w≠t) (e:color z l w=color z l t) (j:T):
    color z l t=color z i j:=by
  subst B
  exact fixedColor ha H fit flat v li ut e j

theorem singleT {A B:ℕ} (u:B=A+1) (ha:0<A) (H:Feasible 3 (A+2) (n+1) z)
    (fit:n≤heightIndex 3 B+1) (flat:¬Active (root 3 z))
    (alone:∀l:T,l≠i → ¬Varies z l):EightCells A z:=by
  subst B
  exact isolatedRow ha H fit flat alone

theorem forceFour (H:Feasible 3 6 14 z) (flat:¬Active (root 3 z)) (V:Varies z i)
    (li:l≠i) (W:Varies z l):FourVary z:=by
  by_cases all:∀u:T,Varies z u
  · obtain ⟨i,l,N,p,q,P,F,G⟩:=packed (A:=3) (B:=4) (D:=5) rfl rfl (by decide)
      H fit729 price729 flat V li W
    exact samePair H flat (all i) N (all l) F G P
  obtain ⟨m,M⟩:=not_forall.mp all
  have N:i≠m:=fun e=>M (e ▸ V)
  have L:l≠m:=fun e=>M (e ▸ W)
  obtain ⟨j,k,kj,E⟩:=(H.restrict i).duplicate (by decide)
  obtain ⟨s,t,ts,F⟩:=(H.restrict l).duplicate (by decide)
  have tight:13≤heightIndex 3 5+1:=by rw [twelfth]
  have X:=fixedT (B:=5) rfl (by decide:0<4) H tight flat M N kj E 0
  have Y:=fixedT (B:=5) rfl (by decide:0<4) H tight flat M L ts F 0
  obtain ⟨p,q,T1,T2,G⟩:=paired (A:=3) (B:=4) rfl (by decide) H fit729 flat V li W
    kj E ts F (X.trans Y.symm)
  exact samePair H flat V li W T1 T2 G

/-- Each of the two repeated pairs now agrees with the other through all four digits. -/
theorem live729 (H:Feasible 3 6 14 z):
    TwoBranches 5 z ∨ EightCells 4 z ∨ FourVary z:=by
  by_cases flat:Active (root 3 z)
  · exact .inl (twin729 H flat)
  right
  have tight:13≤heightIndex 3 5+1:=by rw [twelfth]
  by_cases live:∃i:T,Varies z i
  · obtain ⟨i,V⟩:=live
    by_cases two:∃l:T,l≠i ∧ Varies z l
    · obtain ⟨l,li,W⟩:=two
      exact .inr (forceFour H flat V li W)
    exact .inl (singleT (B:=5) rfl (by decide:0<4) H tight flat
      (i:=i) (fun l li W=>two ⟨l,li,W⟩))
  exact .inl (singleT (B:=5) rfl (by decide:0<4) H tight flat
    (i:=0) (fun l _ W=>live ⟨l,W⟩))

theorem strong729 (H:Feasible 3 6 14 z):
    TwoBranches 5 z ∨ EightCells 4 z ∨ FourEqual z:=by
  rcases live729 H with K|K|⟨_,i,l,N,_,_,p,A,R⟩
  · exact .inl K
  · exact .inr (.inl K)
  exact .inr (.inr ⟨i,l,N,p,A,R⟩)

#print axioms forceFour
#print axioms strong729

end Torus.Pencil.Trio.Reach
