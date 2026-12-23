import TorusFiveArborIncline
import TorusFiveArborCheckII
import TorusFiveArborCheckIII
import TorusFiveArborCheckIV
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def ticket (n:ℕ):Vec :=
   match n with
   | 1=>(9,0,0)
   | 2=>(9,0,1)
   | 3=>(9,1,1)
   | 4=>(9,1,4)
   | 5=>(9,4,4)
   | 6=>(8,0,0)
   | 7=>(8,0,1)
   | 8=>(4,0,0)
   | 9=>(1,0,0)
   | _=>(0,0,0)

theorem ticket_info {a n:ℕ} (H:badge a x y=n) (N:n≠0):
    (unitsFor a,min x y,max x y)=ticket n:=by
  unfold badge at H
  dsimp only at H
  split_ifs at H
  all_goals subst n
  all_goals try contradiction
  all_goals first
    | rw [show a=777 by assumption];simp [unitsFor,ticket];omega
    | rw [show a=566 by assumption];simp [unitsFor,ticket];omega
    | rw [show a=1 by omega];simp [unitsFor,ticket];omega
    | have E:a=33 ∨ a=113:=by omega
      rcases E with rfl|rfl <;> simp [unitsFor,ticket] <;> omega

def votes (M:Map') (u:K) := ∑i:K,unitsFor (M i u)

theorem readAt {a b:ℕ} (H:Wing.layout (scene M u) a b) (A:a≠0) (B:b≠0):
    votes M u=(ticket a).1+2*(ticket b).1 ∧
    ∃x y v w s t:ℕ, votes M (u+1)=x+v+s ∧ votes M (u-1)=y+w+t ∧
      (min (v+t) (w+s),max (v+t) (w+s))=(ticket a).2 ∧
      (min (s+y) (t+x),max (s+y) (t+x))=(ticket b).2 ∧
      (min (x+w) (y+v),max (x+w) (y+v))=(ticket b).2:=by
  obtain ⟨i,U,V,W⟩:=H
  unfold scene at U V W
  have P:=ticket_info U A
  have Q:=ticket_info V B
  have R:=ticket_info W B
  simp only [beam,populations,(by decide:∀i:K,i+1+1=i-1) i,
    (by decide:∀i:K,i-1-1=i+1) i,add_sub_cancel_right,sub_add_cancel,
    (by decide:∀i:K,i+2=i-1) u,(by decide:∀i:K,i-2=i+1) u] at P Q R
  unfold votes
  rw [sum3 _ i,sum3 _ i,sum3 _ i]
  refine ⟨?_,_,_,_,_,_,_,rfl,rfl,congrArg Prod.snd P,congrArg Prod.snd Q,congrArg Prod.snd R⟩
  have E:=congrArg Prod.fst P
  have F:=congrArg Prod.fst Q
  have G:=congrArg Prod.fst R
  dsimp only at E F G
  omega

#print axioms readAt

end Torus.Pencil.Fuse.Arbor
