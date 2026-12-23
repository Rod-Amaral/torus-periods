import TorusFiveArborPairCut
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

theorem PairCut.anchor (E:PairCut p a m D z) (H:Feasible p m n z) (am:a≤m)
    (hx:x<p^a) (hy:y<p^a) (hl:l<p^a) (xy:x≠y) (xl:x≠l) (yl:y≠l)
    (Y:Shallower p a m z x y) (Z:Shallower p a m z x l):
    ¬Line (p^a) (p^(a+D)) (pt p z x) (pt p z y) (pt p z l):=by
  rintro ⟨R,T,U,V,A,B,C,G⟩
  simp only [Int.natCast_pow] at A B C G
  obtain ⟨d,I₁,S₁,E₁⟩:=E.movable hx hy xy Y
  obtain ⟨c,I₂,S₂,E₂⟩:=E.movable hx hl xl Z
  have B':=B.of_dvd (pow_dvd_pow _ (Nat.add_le_add_left I₁ a))
  have G':=G.of_dvd (pow_dvd_pow _ (Nat.add_le_add_left I₂ a))
  have L₁:=S₁.adjustable hx hy xy A B'
  have L₂:=S₂.adjustable hx hl xl C G'
  obtain ⟨y',hy',r,I,X₁,Y₁⟩:=E₁.finish L₁ am hy A B' n
  obtain ⟨l',hl',t,J,X₂,Y₂⟩:=E₂.finish L₂ am hl C G' n
  have hx':=hx.trans_le (Nat.pow_le_pow_right (prime p).pos am)
  have ne₁:x≠y':=by rintro rfl;exact xy (I.symm.eq_of_lt_of_lt hx hy)
  have ne₂:x≠l':=by rintro rfl;exact xl (J.symm.eq_of_lt_of_lt hx hl)
  have ne₃:y'≠l':=by rintro rfl;exact yl ((I.trans J.symm).eq_of_lt_of_lt hy hl)
  apply H.free _ hx' _ hy' _ hl' ne₁ ne₂ ne₃
  exact ⟨r,t,U,V,by rwa [Int.natCast_pow],by rwa [Int.natCast_pow],
    by rwa [Int.natCast_pow],by rwa [Int.natCast_pow]⟩

theorem PairCut.project (E:PairCut p a m D z) (H:Feasible p m n z) (am:a≤m):
    Feasible p a (a+D) z:=by
  refine ⟨H.lip,?_⟩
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

#print axioms PairCut.project

end Divide

end Chain

end Torus
