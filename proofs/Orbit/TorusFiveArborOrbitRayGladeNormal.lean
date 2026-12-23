import TorusFiveArborOrbitRayGladeLoop
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable {G:Route α h} {x y:α} {i j:Fin h} {I J:Finset (Fin h)} {u v w:Word h}

theorem shorten (G:Route α h) (w:Word h) (x:α):
    ∃v:Word h,straight v ∧ v.length≤w.length ∧ (v.length=w.length → v=w) ∧ path G v x=path G w x:=by
  induction w with
  | nil=>exact ⟨[],by simp [straight],le_rfl,fun _=>rfl,rfl⟩
  | cons i w ih=>
    obtain ⟨v,V,L,E,K⟩:=ih
    by_cases H:∀j∈v.head?,i≠j
    · refine ⟨i::v,?_,by simpa using L,?_,by rw [path,path,K]⟩
      · have I:straight [i]:=by simp [straight]
        exact I.next V (by simpa using H)
      intro R
      exact congrArg (List.cons i) (E (by simpa using R))
    push Not at H
    obtain ⟨j,J,rfl⟩:=H
    obtain ⟨u,T⟩:=List.head?_eq_some_iff.mp J
    subst v
    refine ⟨u,List.IsChain.tail V,?_,?_,?_⟩
    · simp only [List.length_cons] at L ⊢
      omega
    · simp only [List.length_cons] at L ⊢
      intro A
      omega
    rw [path,←K,path,G.back]

def Rigid (G:Route α h) (n:ℕ):Prop:=∀x w,¬loop G n x w

theorem Rigid.unique (L:Rigid G (n+n)):Unique G n x I:=
  Unique.of_no_loop (fun w V=>False.elim (L x w V))

theorem Rigid.test (L:Rigid G (n+n)) (U:straight u) (B:u.length≤n) (D:v.length=u.length)
    (E:path G u x=path G v x):u=v:=by
  obtain ⟨w,W,H,Q,K⟩:=shorten G v x
  have P:u=w:=L.unique (I:=univ) _ _ ⟨U,fun _ _=>mem_univ _⟩
    ⟨W,fun _ _=>mem_univ _⟩ B (by omega) (E.trans K.symm)
  exact P.trans (Q (by rw [←P,D]))

end
end Torus.Duplex.Forest
