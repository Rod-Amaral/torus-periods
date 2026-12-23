import TorusFiveArborTwins
import TorusFiveArborPanel
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

theorem Buffer.noSix (R:Buffer z B C p x y) (H:∀i:K,hits z h i p 2=9)
    (Q:∀i:K,hits z h i p 3=6 ∧ 0<outside z h i p 1 1 ∧ 0<outside z h i p 1 2)
    (W:36+x+y≤farther z h p 2 0) (Y:45≤bulk z (h+1) p 2+bulk z (h-1) p 2):False:=by
  have B (i:K):blocks (arr z h i p 1):=
    blockChild R.start.site.state R.start.site.ok.lip (H i) (.inl (by rw [(Q i).1];decide))
  choose f Z using (fun i=>R.start.six (B i) (Q i).1 (Q i).2)
  obtain ⟨i,D⟩:=Wing.repeated f
  have G:beam (counts z h p 3) i (f i) 0=12 ∨ beam (counts z h p 3) i (f i) 0=0:=by
    simp only [beam,counts,add_zero,sub_zero]
    rcases D with ⟨A,C⟩|⟨A,C⟩
    · left
      have E:=Z (i+1)
      have F:=Z (i-1)
      rw [A] at E
      rw [C] at F
      omega
    right
    rw [tag_different (Z _) (Q _).1 A.symm,tag_different (Z _) (Q _).1 C.symm]
  have T:=totals z h i p (f i)
  rw [(Q _).1,(Q _).1] at T
  have P:=R.test (B i) (.inr (.inl (Q i).2.1)) (f i)
  dsimp only at P
  rw [at_digit z h i p 2 (f i) 0,at_digit z h i p 2 (f i) 1,at_digit z h i p 2 (f i) 2,Z,show (2:ℕ)+1=3 by decide] at P
  have U:=P (by decide)
  have L:=far_sum z h p
  omega


theorem Buffer.large (R:Buffer z B C p x y) (H:Unpaired z h i p):
    (∀j:K,hits z (h+1) j p 3=9) ∧ (∀j:K,hits z (h-1) j p 3=9):=by
  obtain ⟨X,Y,_⟩:=R.together H
  simp only [farther,show -(1:K)=2 by decide,show -(2:K)=1 by decide] at X Y
  obtain ⟨_,A,B,_⟩:=Group.trio h
  have P:=H.away _ A.symm
  have Q:=H.away _ B.symm
  have S:=H.exception
  have U:=R.start.limit P (by omega) (by omega) (by
    simp only [farther,add_sub_cancel_right,show -(1:K)=2 by decide,show -(2:K)=1 by decide]
    omega)
  have V:=R.start.limit Q (by omega) (by omega) (by
    simp only [farther,sub_add_cancel]
    omega)

  have I:18≤bulk z h p 3:=by
    rw [bulk,sum3 _ i,H.matchA,H.matchB];omega
  have N:18≤bulk z h p 2:=by
    rw [bulk,sum3 _ i,H.row,H.mate];omega
  have E:=packed_bulk P
  have J:=packed_bulk Q
  have T:=far_sum z h p
  rw [zero_far] at T
  simp only [farther,show -(1:K)=2 by decide,show -(2:K)=1 by decide,show (2:ℕ)+1=3 by decide] at T
  constructor
  · rcases U with U|U
    · exact U
    have D:bulk z (h+1) p 3=18:=by simp [bulk,fun j=>(U j).1,ZMod.card]
    exfalso
    apply R.noSix P U <;>
      simp only [zero_far,show (2:ℕ)+1=3 by decide,add_sub_cancel_right,(by decide:∀h:K,h+1+1=h-1) h] <;> omega
  rcases V with V|V
  · exact V
  have D:bulk z (h-1) p 3=18:=by simp [bulk,fun j=>(V j).1,ZMod.card]
  exfalso
  apply R.noSix Q V <;>
    simp only [zero_far,show (2:ℕ)+1=3 by decide,sub_add_cancel,(by decide:∀h:K,h-1-1=h+1) h] <;> omega

#print axioms Buffer.large

end Torus.Pencil.Fuse.Arbor
