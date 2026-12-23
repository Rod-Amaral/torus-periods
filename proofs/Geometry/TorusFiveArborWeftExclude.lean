import TorusFiveArborWeftKnot
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.Tag.elsewhere (H:F.Tag y x i) (I:i∈F.rowsAt x P):i∉F.rowsAt y P:=
  fun J=>H.1 ((Board.atRows.mp J).trans (Board.atRows.mp I).symm)

theorem Board.Tag.exclude (H:F.Tag y x i) (xy:x≠y)
    (I:i∈F.rowsAt x P) (J:j∈F.rowsAt y P)
    (same:∀T:Finset (Fin t),3≤T.card → i∈T → j∈T → ∀d,d<a → F.Sync T d →
      ∀u,F.bit d i u=F.bit d j u):False:=by
  have ij:i≠j:=fun L=>H.elsewhere I (L.symm ▸ J)
  obtain ⟨N,k,A,B,C⟩:=H
  have ik:i≠k:=fun L=>N (by rw [L,B])
  have jk:j≠k:=by
    intro W
    subst k
    exact N (A.trans ((Board.atRows.mp J).trans (Board.atRows.mp I).symm))
  let T:Finset (Fin t):={i,j,k}
  have big:3≤T.card:=by simp [T,ij,ik,jk]
  apply F.impossible (T:=T) xy (by simp [T]) (by simp [T]) ij big
  intro d L S l M u
  have R:=C T big (by simp [T]) (by simp [T]) d L S u
  have W:=same T big (by simp [T]) (by simp [T]) d L S u
  simp only [T,mem_insert,mem_singleton] at M
  rcases M with rfl|rfl|rfl
  · exact R.1.symm
  · exact W.symm.trans R.1.symm
  exact R.2.symm

theorem Board.Tag.never (H:F.Tag y x i) (xy:x≠y)
    (I:i∈F.rowsAt x P) (J:j∈F.rowsAt y P)
    (E:∀u,F.E (i,x,u)=F.E (j,y,u)):False:=
  H.exclude xy I J (fun _ big hi hj _ lt S u=>S.align (by decide) big lt xy hi hj (E u))

theorem Board.Tag.matching (H:F.Tag y x i) (xy:x≠y)
    (I:F.Inside i x P) (J:F.Inside j y P)
    (E:F.E (i,x,u)=F.E (j,y,u)):j∈F.rowsAt x P:=by
  by_contra Z
  have R:i∈F.rowsAt x P:=Board.atRows.mpr (I 0)
  have L:j∈F.rowsAt y P:=Board.atRows.mpr (J 0)
  have N:i≠j:=fun W=>Z (W ▸ R)
  have A:=Board.inside_iff.mp I
  have B:=Board.inside_iff.mp J
  have C:=(A.dichotomy (by decide) j).resolve_left
    (fun V=>Z (Board.atRows.mpr (Board.inside_iff.mpr V 0)))
  have D:=(B.dichotomy (by decide) i).resolve_left
    (fun V=>H.elsewhere R (Board.atRows.mpr (Board.inside_iff.mpr V 0)))
  exact H.exclude xy R L (fun _ big hi hj _ lt S=>S.commonBit big lt (by decide)
    hi hj N xy A D B C E)

#print axioms Board.Tag.matching
#print axioms Board.Tag.never

end
end Torus.Duplex.Ridge
