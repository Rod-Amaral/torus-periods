import TorusFiveTrioProfile
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem three (i j k:T) (ij:i≠j) (ik:i≠k) (jk:j≠k) : (univ:Finset T)={i,j,k} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le (subset_univ _)
  simp [ij,ik,jk,ZMod.card]

theorem cases3 (i:T) : i=0 ∨ i=1 ∨ i=2 := by
  have:=mem_univ i
  rw [three 0 1 2 (by decide) (by decide) (by decide)] at this
  simpa using this

theorem recode (M:T→T) : triple (M 0) (M 1) (M 2)=M := by
  funext i
  rcases cases3 i with rfl|rfl|rfl
  · simp [triple]
  · simp [triple]
  simp [triple,show (2:T)≠0 by decide,show (2:T)≠1 by decide]

theorem test (M R:T→T) : patterns M R := by
  have h:=check (M 0) (M 1) (M 2) (R 0) (R 1) (R 2)
  rwa [recode,recode] at h

def color (z:ℕ→ℤ) (i:T) := root 3 (child z i)

structure Label (z:ℕ→ℤ) where
  A : T→T
  B : T→T
  C : T→T
  diff : ∀ i,B i≠A i
  same : ∀ i,color z i (B i)=color z i (A i)
  rare : ∀ i,color z i (A i)≠color z i (C i)

def frequent (H:Label z) (i:T) := color z i (H.A i)
def single (H:Label z) (i:T) := color z i (H.C i)

theorem label_exists (u:Feasible 3 (a+2) (n+1) z)
    (act:∀ i:T,Active (root 3 (child z i))) : Nonempty (Label z) := by
  have pick (i:T) : ∃j k m:T,k≠j ∧ color z i k=color z i j ∧ color z i j≠color z i m := by
    obtain ⟨j,k,d,e⟩:=(u.restrict i).duplicate (by decide)
    obtain ⟨v,w,h⟩:=act i
    by_cases g:color z i j=color z i v
    · exact ⟨j,k,w,d,e,fun t=>h (g.symm.trans t)⟩
    exact ⟨j,k,v,d,e,g⟩
  choose A B C x y w using pick
  exact ⟨⟨A,B,C,x,y,w⟩⟩

theorem Label.sum (H:Label z) (i:T) (f:T→ℕ) :
    ∑j:T,f j=f (H.A i)+f (H.B i)+f (H.C i) := by
  have ac:H.A i≠H.C i:=fun h=>H.rare i (congrArg (color z i) h)
  have bc:H.B i≠H.C i:=fun h=>H.rare i ((H.same i).symm.trans (congrArg (color z i) h))
  have ab:=Ne.symm (H.diff i)
  rw [three (H.A i) (H.B i) (H.C i) ab ac bc]
  simp [ab,ac,bc,add_assoc]

#print axioms test
#print axioms label_exists

end Torus.Pencil.Trio
