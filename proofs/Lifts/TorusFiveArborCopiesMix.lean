import TorusFiveArborCopiesSharp
import TorusFiveDuoPrefix
import TorusFiveParabolaOverlap
namespace Torus.Mirror.Spin.Exchange
open Finset Parabola
open scoped Classical
variable {p d:ℕ} [Fact p.Prime] {S T:Finset (ZMod p)} {x y z:ZMod p} {f g:ZMod p→ZMod p}
variable {A B:ZMod p→Fin d} {i j:Fin d}

variable {P Q R:XY p}

def block (f g:ZMod p→ZMod p) (A:ZMod p→Fin d) (i:Fin d):Finset (XY p):=
  (classOf f g A i).image (pt f)

theorem inside (X:P∈block f g A i):P∈graph f:=image_mono _ (subset_univ _) X

theorem outside (X:P∈block f g A i):P∉graph g:=by
  intro Y
  obtain ⟨x,I,rfl⟩:=mem_image.mp X
  obtain ⟨y,_,E⟩:=mem_image.mp Y
  have K:y=x:=congrArg Prod.fst E
  subst y
  exact mem_regular.mp (mem_filter.mp I).1 (congrArg Prod.snd E.symm)

theorem avoid (D:i≠j) (H:ClosedColors f g A B)
    (X:P∈block f g A i) (Y:Q∈block f g A i) (Z:R∈block g f B j)
    (E:P≠Q):det P Q R≠0:=by
  obtain ⟨x,I,rfl⟩:=mem_image.mp X
  obtain ⟨y,J,rfl⟩:=mem_image.mp Y
  obtain ⟨v,V,rfl⟩:=mem_image.mp Z
  obtain ⟨L,M⟩:=mem_filter.mp I
  obtain ⟨N,O⟩:=mem_filter.mp J
  obtain ⟨U,W⟩:=mem_filter.mp V
  rw [symm_regular] at U
  intro t
  exact D (M.symm.trans ((H x L y N (fun e=>E (congrArg _ e)) (M.trans O.symm)
    v U t).symm.trans W))

theorem rotate (P Q R:XY p):det P Q R=det Q R P:=by unfold det;ring

theorem joined (D:i≠j) (L:ClosedColors f g A B) (R:ClosedColors g f B A)
    (H:Arc (graph f)) (K:Arc (graph g)):
    Arc (block f g A i∪block g f B j):=by
  intro a X b Y c Z U V W
  rcases mem_union.mp X with X|X <;>rcases mem_union.mp Y with Y|Y <;>
    rcases mem_union.mp Z with Z|Z
  · exact H _ (inside X) _ (inside Y) _ (inside Z) U V W
  · exact avoid D L X Y Z U
  · rw [rotate,rotate b];exact avoid D L Z X Y V.symm
  · rw [rotate];exact avoid D.symm R Y Z X W
  · rw [rotate];exact avoid D L Y Z X W
  · rw [rotate,rotate b];exact avoid D.symm R Z X Y V.symm
  · exact avoid D.symm R X Y Z U
  exact K _ (inside X) _ (inside Y) _ (inside Z) U V W

#print axioms joined

end Torus.Mirror.Spin.Exchange
