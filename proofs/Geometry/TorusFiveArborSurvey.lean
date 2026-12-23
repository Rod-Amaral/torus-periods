import TorusFiveArborTicket
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def Main (M:Map') (u:K) (a b:ℕ) := Wing.layout (scene M u) a b

def group (z:ℕ→ℤ) (p:ℤ) (d:ℕ) :=∑h:K,bulk z h p d
theorem group_eq (z:ℕ→ℤ) (p:ℤ) (d:ℕ):
    group z p d=∑x∈range 81,if z x≡p [ZMOD (3:ℤ)^d] then 1 else 0:=by
  rw [total_grid];rfl

theorem Level.tally (H:Level z B C p) (u:K):
    group z (augment p 2 u) 3=3*votes (design z p) u:=by
  rw [group,votes,mul_sum]
  exact sum_congr rfl fun h _=>H.sizes h u

theorem Level.election (H:Level z B C p) (u:K):
    ∑h:K,∑v:K,masses (Plate z C p u) h v=3*votes (design z p) u:=by
  rw [←H.tally]
  apply sum_congr rfl
  intro h _
  simp only [plateAt,Wing.strip,bulk]
  rw [sum_comm]
  exact sum_congr rfl (fun i _=>census z h i (augment p 2 u) 1)

theorem survey (H:focus (scene M u)):
    19≤votes M u ∧ votes M (u+1)≤4 ∧ votes M (u-1)≤4 ∧
    (Main M u 1 1 ∧ votes M (u+1)=0 ∧ votes M (u-1)=0 ∨
     Main M u 6 2 ∧ votes M (u+1)+votes M (u-1)=1 ∨
     Main M u 3 7 ∨ Main M u 8 4 ∨
     Main M u 9 5 ∧ votes M (u+1)=4 ∧ votes M (u-1)=4):=by
  unfold Main
  rcases H with F|F|F|F|F <;>
    obtain ⟨A,x,y,v,w,s,t,B,D,E,G,J⟩:=readAt F (by decide) (by decide) <;>
    simp only [ticket,Prod.mk.injEq] at A E G J
  · exact ⟨by omega,by omega,by omega,.inl ⟨F,by omega,by omega⟩⟩
  · exact ⟨by omega,by omega,by omega,.inr (.inl ⟨F,by omega⟩)⟩
  · exact ⟨by omega,by omega,by omega,.inr (.inr (.inl F))⟩
  · exact ⟨by omega,by omega,by omega,.inr (.inr (.inr (.inl F)))⟩
  exact ⟨by omega,by omega,by omega,.inr (.inr (.inr (.inr ⟨F,by omega,by omega⟩)))⟩

#print axioms survey
#print axioms Level.election

end Torus.Pencil.Fuse.Arbor
