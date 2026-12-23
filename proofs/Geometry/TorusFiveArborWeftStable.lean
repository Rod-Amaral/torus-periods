import TorusFiveArborWeftLimit
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.in_good (F:Board 3 a (b+1) t) (xy:x≠y)
    (m:2≤(F.rowsAt x P).card) (n:3≤(F.rowsAt y P).card):
    F.incoming x y P+F.incoming y x P+2*(F.rowsAt x P).card≤
      (F.rowsAt x P).card+(F.rowsAt y P).card:=by
  suffices U:∃g:Fin t→Fin t,Set.InjOn g ↑(F.rowsAt x P) ∧
      ∀i∈F.rowsAt x P,g i∈F.rowsAt y P ∧ ¬F.Tag y x i ∧ ¬F.Tag x y (g i) by
    obtain ⟨g,G,M⟩:=U
    have X:=F.minusIn x y P
    have Y:=F.minusIn y x P
    have R:(F.rowsAt x P)⊆(F.rowsAt x P).filter (fun i=>¬F.Tag y x i):=by
      intro i I
      exact mem_filter.mpr ⟨I,(M i I).2.1⟩
    have S:((F.rowsAt x P).image g)⊆(F.rowsAt y P).filter (fun i=>¬F.Tag x y i):=by
      intro j J
      obtain ⟨i,I,rfl⟩:=mem_image.mp J
      exact mem_filter.mpr ⟨(M i I).1,(M i I).2.2⟩
    have:=card_le_card R
    have W:=card_le_card S
    rw [card_image_of_injOn G] at W
    omega
  by_cases L:∃i∈F.rowsAt x P,F.Moves i x b
  · obtain ⟨i,I,M⟩:=L
    have U:=Board.row_inside m I
    refine ⟨id,Set.injOn_id _,?_⟩
    intro j J
    have V:=Board.row_inside m J
    have R:j∈F.rowsAt y P:=Board.atRows.mpr (V.cross (U.linked V M) xy n 0)
    exact ⟨R,fun H=>H.elsewhere J R,fun H=>H.elsewhere R J⟩
  push Not at L
  choose g G E using (fun i=>Board.at_three n (F.stemAt x i 0))
  have U (i) (I:i∈F.rowsAt x P) (u):
      F.E (i,x,u)=F.E (g i,y,u):=by
    have A:=Board.row_inside m I
    have B:=Board.row_inside (by omega:2≤(F.rowsAt y P).card) (G i)
    exact (A.solid (L _ I) u).trans ((A.join B (E i).symm).trans
      (B.solid (Board.three_still n (G i)) u).symm)
  refine ⟨g,?_,?_⟩
  · intro i I j J K
    apply F.col_inj (by decide) x 0
    exact (U i I _).trans (by rw [K];exact (U j J _).symm)
  intro i I
  exact ⟨G i,fun H=>H.never xy I (G i) (U i I),fun H=>H.never xy.symm (G i) I
    (fun u=>(U i I u).symm)⟩

#print axioms Board.in_good

end
end Torus.Duplex.Ridge
