import TorusFiveArborChoiceMove
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

namespace Divide
open Torus.Pencil.Arbor.Depth
variable {U V R T X Y:ℤ} {D h c t:ℕ}

theorem Chosen.anchor (E:Chosen p a m D z w) (H:Feasible p m n z) (am:a≤m)
    (hx:x<p^a) (hy:y<p^a) (hl:l<p^a) (xy:x≠y) (xl:x≠l) (yl:y≠l)
    (Y:Shallower p a m z x y) (Z:Shallower p a m z x l):
    ¬Line (p^a) (p^(a+D)) (pt p w x) (pt p w y) (pt p w l):=by
  rintro ⟨R,T,U,V,A,B,C,G⟩
  simp only [Int.natCast_pow] at A B C G
  obtain ⟨u,hu,X,_,W⟩:=E.get x hx
  obtain ⟨y',hy',r,I,X₁,Y₁⟩:=E.correct am hx hy xy Y X W A B n
  obtain ⟨l',hl',t,J,X₂,Y₂⟩:=E.correct am hx hl xl Z X W C G n
  have ne₁:u≠y':=by rintro rfl;exact xy ((X.trans I.symm).eq_of_lt_of_lt hx hy)
  have ne₂:u≠l':=by rintro rfl;exact xl ((X.trans J.symm).eq_of_lt_of_lt hx hl)
  have ne₃:y'≠l':=by rintro rfl;exact yl ((I.trans J.symm).eq_of_lt_of_lt hy hl)
  apply H.free _ hu _ hy' _ hl' ne₁ ne₂ ne₃
  exact ⟨r,t,U,V,by rwa [Int.natCast_pow],by rwa [Int.natCast_pow],
    by rwa [Int.natCast_pow],by rwa [Int.natCast_pow]⟩

theorem Chosen.project (E:Chosen p a m D z w) (H:Feasible p m n z) (am:a≤m):
    Feasible p a (a+D) w:=by
  refine ⟨E.lip,?_⟩
  intro x hx y hy l hl xy xl yl L
  have X:=E.anchor H am hx hy hl xy xl yl
  have Y:=E.anchor H am hy hl hx yl xy.symm xl.symm
  have Z:=E.anchor H am hl hx hy xl.symm yl.symm xy
  rcases Shallower.total p a m z x y with Q|Q
  · rcases Shallower.total p a m z x l with R|R
    · exact X Q R L
    exact Z R (R.trans Q) (rotateLine (rotateLine L))
  rcases Shallower.total p a m z y l with R|R
  · exact Y R Q (rotateLine L)
  exact Z (R.trans Q) R (rotateLine (rotateLine L))

theorem Choices.block (E:Choices p a m (d+1) z) (H:Feasible p m n z) (am:a≤m):
    Block p a (a+(d+1)):=by
  obtain ⟨w,W⟩:=E.pick H.lip
  exact ⟨d,by omega,w,W.project H am,W.short am⟩

theorem choice_iff (hk:0<k) (kh:k≤h):
    (∃z,Feasible p (a+k) (a+(d+1)+h) z ∧ Choices p a (a+k) (d+1) z) ∧ heightIndex p k≤h ↔
      Splits p a k (d+1) (a+(d+1)+h):=by
  constructor
  · rintro ⟨⟨z,H,E⟩,L⟩
    exact (splitting hk kh).mpr ⟨E.block H (by omega),L⟩
  intro T
  have L:=((splitting hk kh).mp T).2
  obtain ⟨z,H,Q,S⟩:=T
  exact ⟨⟨z,H,((Almost.weaken Q).pairCut S).choices (by omega)⟩,L⟩

#print axioms Chosen.project
#print axioms Choices.block
#print axioms choice_iff

end Divide

end Chain

end Torus
