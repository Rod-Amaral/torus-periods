import TorusFiveArborRealStrong
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}

theorem reverse {P Q:Point} (A:Near.Apart p a P Q):Near.Apart p a Q P:=by
  constructor
  · intro H
    exact A.1 (by rwa [←neg_sub,dvd_neg])
  intro u U T
  rw [←neg_sub,dvd_neg]
  exact A.2 u U (by rwa [←neg_sub,dvd_neg])

theorem fill (hp:p.Prime) (S:Near.Split p a f V) (J:V.card<p^a*2):
    ∃P,Near.Split p a (extra f P) (plus V):=by
  obtain ⟨g,G⟩:=S
  obtain ⟨x,b,T⟩:=empty_slot hp J f g
  let U:=V.filter fun i=>g i=b
  have C:Clean p a f U:=by
    intro i I j J N
    obtain ⟨P,Y⟩:=mem_filter.mp I
    obtain ⟨Q,Z⟩:=mem_filter.mp J
    exact G i P j Q N (Y.trans Z.symm)
  obtain ⟨y,Y⟩:=nearest C (x:=x) (fun i I=>T i (mem_filter.mp I).1 (mem_filter.mp I).2)
  refine ⟨(x,y),fun i=>Option.elim i b g,?_⟩
  intro i I j J N D
  cases i <;> cases j <;> simp only [plus,mem_insert,mem_image,Option.some.injEq,
      Option.elim,reduceCtorEq,false_or,
      exists_eq_right,extra] at I J D N ⊢
  · exact (N rfl).elim
  · exact Y _ (mem_filter.mpr ⟨J,D.symm⟩)
  · exact reverse (Y _ (mem_filter.mpr ⟨I,D⟩))
  exact G _ I _ J (fun w=>N (congrArg some w)) D

theorem limit (S:Near.Split p a f V):Bound (p^a) 2 f V:=by
  obtain ⟨g,G⟩:=S
  intro t c
  by_contra! L
  obtain ⟨i,j,k,I,J,K,N,U,W⟩:=two_lt_card_iff.mp L
  have M (x y) (X:x∈pick (p^a) (fun u=>t*u+c) f V)
      (Y:y∈pick (p^a) (fun u=>t*u+c) f V) (D:x≠y):g x≠g y:=by
    obtain ⟨X,P⟩:=mem_filter.mp X
    obtain ⟨Y,Q⟩:=mem_filter.mp Y
    exact fun e=>exclude (G _ X _ Y D e) (t:=t) (c:=c) P Q
  have:=M _ _ I J N
  have:=M _ _ I K U
  have:=M _ _ J K W
  cases A:g i <;> cases B:g j <;> cases C:g k <;>simp_all only [ne_eq,not_true_eq_false]

end Genuine

end Torus.Projection.Energy.Fill
