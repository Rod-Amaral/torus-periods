import TorusFiveArborFee
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

set_option maxHeartbeats 1300000
theorem Family.commonAt (F:Family z B C p) (L:leads z p i u) (j:K):leads z p j u:=by
  obtain ⟨v,V⟩:∃v,leads z p j v:=(F.level j).location
  have E:19≤weightAt z p j v:=(survey V).1
  obtain ⟨A,D⟩:=(F.level i).reduce F.high L
  rw [F.fee L (by decide:(1:K)≠0)] at A
  rw [F.fee L (by decide:(2:K)≠0),(by decide:∀a:K,a+2=a-1) u,
    (by decide:∀a:K,a-2=a+1) u] at D
  have G:=mem_univ j
  rw [(Group.trio i).1] at G
  simp only [mem_insert,mem_singleton] at G
  have T:=mem_univ v
  rw [(Group.trio u).1] at T
  simp only [mem_insert,mem_singleton] at T
  rcases G with rfl|rfl|rfl
  · exact L
  all_goals rcases T with rfl|rfl|rfl
  · exact V
  · omega
  · omega
  · exact V
  · omega
  · omega

def passX (z:ℕ→ℤ) (p:ℤ) (i u:K):= weightAt z p (i+1) (u+1)+weightAt z p (i-1) (u-1)
def passY (z:ℕ→ℤ) (p:ℤ) (i u:K):= weightAt z p (i+1) (u-1)+weightAt z p (i-1) (u+1)

theorem Family.due (F:Family z B C p) (L:leads z p i u):
    loss (child z i) (next4 z C i) (augment p 2 u) 1=passX z p i u ∧
    loss (child z i) (next4 z C i) (augment p 2 u) 2=passY z p i u ∧
    passX z p i u≤8 ∧ passY z p i u≤8:=by
  obtain ⟨_,A,B,_⟩:=survey (F.commonAt L (i+1))
  obtain ⟨_,D,E,_⟩:=survey (F.commonAt L (i-1))
  rw [F.fee L (by decide:(1:K)≠0),F.fee L (by decide:(2:K)≠0),
    (by decide:∀a:K,a+2=a-1) u,(by decide:∀a:K,a-2=a+1) u]
  exact ⟨rfl,rfl,Nat.add_le_add A E,Nat.add_le_add B D⟩

#print axioms Family.due

end Torus.Pencil.Fuse.Arbor
