import TorusFiveArborRealLaw
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}


variable {g:κ→Point} {U:Finset κ} {A B:Point}

def Holds (m k:ℕ) (f:ι→Point) (V:Finset ι) (P:Point) :=
  ∃(κ:Type) (g:κ→Point) (U:Finset κ), V.card+U.card=m*k ∧ Supplied m k f V g U ∧
    ∃i∈U,Same m P (g i)

theorem Holds.hole (A:Holds m k f V P):Hole m k f V P:=by
  obtain ⟨κ,g,U,_,S,i,I,T⟩:=A
  exact fun _ _ B=>S.member I _ _ (B.move T)

theorem Holds.move (A:Holds m k f V P) (D:Same m Q P):Holds m k f V Q:=by
  obtain ⟨κ,g,U,X,S,i,I,T⟩:=A
  exact ⟨κ,g,U,X,S,i,I,D.trans T⟩

theorem FullCount.locate (A:FullCount m k f V) (J:(pick m (fun h=>t*h+c) f V).card<k):
    ∃P,Holds m k f V P ∧ Pass m t c P:=by
  obtain ⟨κ,g,U,X,S⟩:=A
  obtain ⟨i,I,B⟩:=S.short_iff.mp J
  exact ⟨g i,⟨κ,g,U,X,S,i,I,.refl _,.refl _⟩,B⟩

theorem FullCount.find (A:FullCount m k f V) (J:V.card<m*k):
    ∃P,Holds m k f V P:=by
  obtain ⟨κ,g,U,X,S⟩:=A
  obtain ⟨i,I⟩:=card_pos.mp (by omega:0<U.card)
  exact ⟨g i,κ,g,U,X,S,i,I,.refl _,.refl _⟩

theorem Holds.take (A:Holds m k f V P):FullCount m k (extra f P) (plus V):=by
  obtain ⟨κ,g,U,X,S,i,I,T⟩:=A
  refine ⟨κ,g,U.erase i,?_,?_⟩
  · have L:=card_pos.mpr (show U.Nonempty from ⟨i,I⟩)
    rw [plus_card,card_erase_of_mem I];omega
  intro t c
  have B:=S t c
  rw [plus_pick]
  have E:Pass m t c P ↔ Pass m t c (g i):=⟨fun h=>h.move T,fun h=>h.move T.symm⟩
  unfold Pass at E
  have R:=add_sum_erase U (fun j=>if (g j).1≡t*(g j).2+c [ZMOD m] then 1 else (0:ℕ)) I
  rw [pick,pick,card_filter,card_filter] at B ⊢
  simp only [E]
  omega

end Genuine

end Torus.Projection.Energy.Fill
