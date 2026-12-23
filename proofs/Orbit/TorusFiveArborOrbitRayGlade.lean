import TorusFiveArborOrbitRayForestBlock
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

abbrev Word (h:ℕ):=List (Fin h)

def straight (w:Word h):Prop:=w.IsChain (·≠·)

def legal (w:Word h) (I:Finset (Fin h)):Prop:=straight w ∧ ∀i∈w.getLast?,i∈I

def path (G:Route α h):Word h → α → α
 | [],x=>x
 | i::w,x=>G.go i (path G w x)

variable {G:Route α h} {x y:α} {i j:Fin h} {I J:Finset (Fin h)} {u v w:Word h}

theorem path_mul (G:Route α h) (v w:Word h) (x:α):
    path G (v++w) x=path G v (path G w x):=by
  induction v with
  | nil=>rfl
  | cons i v ih=>simp only [List.cons_append,path,ih]

theorem path_rev (G:Route α h) (w:Word h) (x:α):path G w.reverse (path G w x)=x:=by
  induction w with
  | nil=>rfl
  | cons i v ih=>rw [List.reverse_cons,path_mul,path,path,path,G.back,ih]

theorem path_step (G:Route α h) (w:Word h) (x:α) (i:Fin h):
    path G (w++[i]) x=path G w (G.go i x):=path_mul _ _ _ _

theorem straight.rev (H:straight w):straight w.reverse:=by
  rw [straight,List.isChain_reverse]
  exact List.IsChain.imp (fun {_ _} E=>Ne.symm E) H

theorem straight.next (U:straight u) (V:straight v)
    (H:∀i∈u.getLast?,∀j∈v.head?,i≠j):straight (u++v):=
  List.IsChain.append U V H

theorem legal_nil (I:Finset (Fin h)):legal [] I:=by simp [legal,straight]

theorem legal.next (U:legal w (skip i)) (H:i∈I):legal (w++[i]) I:=by
  refine ⟨U.1.next (by simp [straight]) ?_,?_⟩
  · intro j J a A
    have B:i=a:=by simpa using A
    exact B ▸ skip_mem.mp (U.2 _ J)
  simpa using H

theorem located (Y:y∈branch G n x I):∃w:Word h,legal w I ∧ w.length≤n ∧ path G w x=y:=by
  induction n generalizing x y I with
  | zero=>exact ⟨[],legal_nil _,le_rfl,Eq.symm (show y=x from Y)⟩
  | succ n ih=>
    rcases Y with E|⟨i,U,W⟩
    · exact ⟨[],legal_nil _,Nat.zero_le _,E.symm⟩
    obtain ⟨w,J,B,K⟩:=ih W
    exact ⟨w++[i],J.next U,by simp [B],by rw [path_step,K]⟩

end
end Torus.Duplex.Forest
