import TorusFiveArborOutside
import TorusFiveArborNoFour
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

structure Cluster (z:ℕ→ℤ) (B:ℕ) (C:Policy 3) (p:ℤ) (i u:K):Prop where
  family : Family z B C p
  high : 4<B
  center : leads z p i u
  fifth : fifthClass z p i u
  plus : firstClass z p (i+1) u
  minus : firstClass z p (i-1) u

theorem Family.cluster (F:Family z B C p) (g:4<B):∃i u:K,Cluster z B C p i u:=by
  obtain ⟨i,u,L,T,X,Y⟩:=F.isolate
  rcases T with T|T
  · exact ((F.level i).noFirst g T.1 X Y).elim
  obtain ⟨U,V⟩:=F.onlyOne L T
  exact ⟨i,u,F,g,L,T,U,V⟩

def equalLoss (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (u:K) :=
  loss z C (augment p 2 u) 1=4 ∧ loss z C (augment p 2 u) 2=4

theorem Cluster.equal (G:Cluster z B C p i u):
    equalLoss (child z (i+1)) (next4 z C (i+1)) p u ∧
    equalLoss (child z (i-1)) (next4 z C (i-1)) p u:=by
  have H (j:K):=G.family.due (G.family.commonAt G.center j)
  obtain ⟨X,Y,_⟩:=H (i+1)
  obtain ⟨A,D,_⟩:=H (i-1)
  unfold equalLoss
  rw [X,Y,A,D]
  simp only [passX,passY,(by decide:∀i:K,i+1+1=i-1) i,(by decide:∀i:K,i-1-1=i+1) i,
    add_sub_cancel_right,sub_add_cancel,G.fifth.2.1,G.fifth.2.2,G.plus.2.1,G.plus.2.2,
    G.minus.2.1,G.minus.2.2,Nat.add_zero,Nat.zero_add,and_self]

theorem amount_span (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (u v h:K):
    amount 4 z (augment (augment p 2 u) 3 v)=masses (Plate z C p u) h v+
      masses (Plate z C p u) (h+1) v+masses (Plate z C p u) (h-1) v:=by
  change (∑x∈range 81, if z x≡augment (augment p 2 u) 3 v [ZMOD (3:ℤ)^4] then 1 else 0)=_
  rw [←group_eq,group,sum3 _ h,plateAt,plateAt,plateAt];rfl

theorem Level.spread (H:Level z B C p) (g:3<B) (P:Main (design z p) u 1 1)
    (X:equalLoss z C p u) (v:K):
    24≤amount 4 z (augment (augment p 2 u) 3 v) ∧ amount 4 z (augment (augment p 2 u) 3 v)≤30:=by
  rw [amount_span z C p u v 0,zero_add,show (0:K)-1=2 by decide]
  exact (H.paired g P X.1 X.2).1 v

theorem Level.ceiling (H:Level z B C p) (P:Main (design z p) u 9 5) (v:K):
    amount 4 z (augment (augment p 2 u) 3 v)≤33:=by
  obtain ⟨h,E,F,G⟩:=P
  rw [amount_span z C p u v h]
  have A:=H.chartAt h u (by omega)
  rw [E] at A
  simp only [forms,List.mem_singleton] at A
  have W:=extreme A v
  have U (j:K) (V:scene (design z p) u j=5):masses (Plate z C p u) j v≤15:=by
    have D:=H.chartAt j u (by omega)
    rw [V] at D
    simp only [forms,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with D|D <;> have:=extreme D v <;> unfold masses <;> omega
  have R:=U _ F
  have S:=U _ G
  unfold masses at *
  omega

#print axioms Family.cluster
#print axioms Level.ceiling

end Torus.Pencil.Fuse.Arbor
