import TorusFiveEnvTerminal
namespace Torus.Pencil.Fuse.Envelope
open Finset

variable {i j k v w r:K} {a b c:Letter} {M:Map'} {C:K→ℕ}

def budget (x y z:ℕ) (u:K) := if u=0 then x else if u=1 then y else z
theorem b0 (x y z:ℕ):budget x y z 0=x:=by simp [budget]
theorem b1 (x y z:ℕ):budget x y z 1=y:=by simp [budget]
theorem b2 (x y z:ℕ):budget x y z 2=z:=by simp [budget,show (2:K)≠0 by decide,show (2:K)≠1 by decide]

variable {x y z m:ℕ}

theorem expand (L:legal M x y z) (X:x≤3) (Y:y≤3) (Z:z≤3):
    Admits M (budget x y z):=by
  unfold legal allows at L
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at L
  constructor
  · intro r;rcases digits r with rfl|rfl|rfl <;> simp only [b0,b1,b2] <;> assumption
  · intro i j
    have:=L i j;omega
  · intro i j n r
    have:=L i j
    rcases digits r with rfl|rfl|rfl <;> simp only [b0,b1,b2] <;> omega
  · intro i j n
    have H:=L i j
    by_cases Q:beam M i j 0=0 ∧ x=3
    · exact ⟨0,by rwa [b0]⟩
    by_cases Q':beam M i j 1=0 ∧ y=3
    · exact ⟨1,by rwa [b1]⟩
    exact ⟨2,by rw [b2];omega⟩
  · intro i j n r
    have:=L i j
    rcases digits r with rfl|rfl|rfl <;> simp only [b0,b1,b2] <;> omega

theorem Admits.grow (H:Admits M C) {D:K→ℕ} (more:∀i,C i≤D i) (small:∀i,D i≤3) : Admits M D:=by
  refine ⟨small,H.three,fun i j n r=>(H.cost i j n r).trans (more _),?_,?_⟩
  · intro i j h
    obtain ⟨r,F,X⟩:=H.twin i j h
    exact ⟨r,F,le_antisymm (small _) (X.ge.trans (more _))⟩
  · intro i j h r
    obtain ⟨F,X⟩:=H.triple i j h r
    exact ⟨F,le_antisymm (small _) (X.ge.trans (more _))⟩

def Possible (m x y z:ℕ) : Prop :=
  ∃ (M:Map') (a b c:Letter),key (kind a) (kind b) (kind c)=m ∧
    Profile M 0 a ∧ Profile M 1 b ∧ Profile M 2 c ∧ Admits M (budget x y z)

theorem build (a b c:Letter) (t s:K)
    (H:legal (turn (grid a b c t) 0 s) x y z) (X:x≤3) (Y:y≤3) (Z:z≤3):
    Possible (key (kind a) (kind b) (kind c)) x y z:=by
  refine ⟨_,a,b,c,rfl,?_,?_,?_,expand H X Y Z⟩
  · exact ⟨0,fun j=>by simp [turn,grid]⟩
  · exact ⟨-s,fun j=>by simp [turn,grid]⟩
  · refine ⟨t-2*s,fun j=>?_⟩
    simp only [turn,grid,ite_eq_right (by decide:(2:K)≠0),ite_eq_right (by decide:(2:K)≠1)]
    congr 1;ring

theorem Possible.grow {l n p:ℕ} (H:Possible m l n p) (e:accept l n p x y z=true)
    (X:x≤3) (Y:y≤3) (Z:z≤3): Possible m x y z:=by
  obtain ⟨M,a,b,c,A,B,D,E,F⟩:=H
  simp only [accept,decide_eq_true_eq] at e
  refine ⟨M,a,b,c,A,B,D,E,F.grow ?_ ?_⟩ <;> intro i <;>
    rcases digits i with rfl|rfl|rfl <;> simp only [b0,b1,b2] <;> omega

#print axioms build

end Torus.Pencil.Fuse.Envelope
