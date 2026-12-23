import TorusFiveArborOrbitRayGladeTree
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable {G:Route α h} {x y:α} {i j:Fin h} {I J:Finset (Fin h)} {u v w:Word h}

def loop (G:Route α h) (m:ℕ) (x:α) (w:Word h):Prop:=
  w≠[] ∧ straight w ∧ w.length≤m ∧ path G w x=x

theorem legal.tail' (U:legal (i::u) I):legal u I:=by
  refine ⟨List.IsChain.tail U.1,?_⟩
  intro j J
  obtain ⟨v,E⟩:=List.getLast?_eq_some_iff.mp J
  apply U.2
  rw [E,←List.cons_append,List.getLast?_concat]
  exact rfl

theorem legal.close (U:legal (i::u) I) (V:legal (j::v) I) (N:i≠j):
    legal ((j::v).reverse++(i::u)) I:=by
  refine ⟨V.1.rev.next U.1 ?_,?_⟩
  · intro a A b B
    have X:j=a:=by simpa using A
    have Y:i=b:=by simpa using B
    exact X ▸ Y ▸ N.symm
  simpa [List.getLast?_append,List.getLast?_cons] using U.2

theorem collision (U:legal u I) (V:legal v I) (D:u≠v) (B:v.length≤u.length)
    (E:path G u x=path G v x):
    ∃w:Word h,loop G (u.length+v.length) x w ∧ legal w I:=by
  induction u generalizing v with
  | nil=>simp at B;exact (D B.symm).elim
  | cons i u ih=>
    cases v with
    | nil=>exact ⟨i::u,⟨by simp,U.1,by simp,E⟩,U⟩
    | cons j v=>
      by_cases W:i=j
      · subst j
        have K:=congrArg (G.go i) E
        simp only [path,G.back] at K
        obtain ⟨w,⟨P,C,L,R⟩,Y⟩:=ih U.tail' V.tail' (fun H=>D (by rw [H])) (by simpa using B) K
        exact ⟨w,⟨P,C,by simp only [List.length_cons];omega,R⟩,Y⟩
      have A:=U.close V W
      refine ⟨_,⟨by simp,A.1,by simp only [List.length_append,List.length_reverse,List.length_cons];omega,?_⟩,A⟩
      rw [path_mul,E,path_rev]

theorem Unique.of_no_loop (L:∀w:Word h,loop G (n+n) x w → ¬legal w I):Unique G n x I:=by
  have K (u v:Word h) (U:legal u I) (V:legal v I) (B:u.length≤n) (D:v.length≤u.length)
      (E:path G u x=path G v x):u=v:=by
    by_contra A
    obtain ⟨w,⟨P,C,W,R⟩,Y⟩:=collision U V A D E
    exact L _ ⟨P,C,by omega,R⟩ Y
  intro u v U V A B E
  rcases Nat.le_total u.length v.length with D|D
  · exact (K v u V U B D E.symm).symm
  exact K u v U V A D E

end
end Torus.Duplex.Forest
