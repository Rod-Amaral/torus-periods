import TorusFiveArborOrbitRayGlade
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable {G:Route α h} {x y:α} {i j:Fin h} {I J:Finset (Fin h)} {u v w:Word h}

def Unique (G:Route α h) (n:ℕ) (x:α) (I:Finset (Fin h)):Prop:=
  ∀v w:Word h,legal v I → legal w I → v.length≤n → w.length≤n →
    path G v x=path G w x → v=w

theorem Unique.child (L:Unique G (n+1) x I) (J:i∈I):Unique G n (G.go i x) (skip i):=by
  intro v w V W A B E
  have K:=L (v++[i]) (w++[i]) (V.next J) (W.next J) (by simp [A]) (by simp [B])
    (by rw [path_step,path_step,E])
  exact List.append_cancel_right K

theorem Unique.tree' (L:Unique G n x I):tree G n x I:=by
  induction n generalizing x I with
  | zero=>trivial
  | succ n ih=>
    rw [tree]
    refine ⟨⟨?_,?_⟩,fun i W=>ih (L.child W)⟩
    · intro i J E
      obtain ⟨w,W,B,H⟩:=located E
      have N:=L (w++[i]) [] (W.next J) (legal_nil _) (by simp [B]) (Nat.zero_le _)
        (by rw [path_step,H,path])
      simp at N
    intro i A j B D
    apply Set.disjoint_left.mpr
    intro y P Q
    obtain ⟨v,V,S,H⟩:=located P
    obtain ⟨w,W,T,K⟩:=located Q
    have N:=L (v++[i]) (w++[j]) (V.next A) (W.next B) (by simp [S]) (by simp [T])
      (by rw [path_step,path_step,H,K])
    have E:=congrArg List.getLast? N
    rw [List.getLast?_concat,List.getLast?_concat] at E
    exact D (Option.some.inj E)

end
end Torus.Duplex.Forest
