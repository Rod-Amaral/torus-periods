import TorusFiveArborRealHolds
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}


variable {g:κ→Point} {U:Finset κ} {A B:Point}

theorem inside (D:Pass n t c P):
    pick n (fun h=>t*h+c) (extra f P) (plus V)=plus (pick n (fun h=>t*h+c) f V):=by
  unfold Pass at D
  ext i
  rw [pick,mem_filter]
  cases i <;>simp [plus,pick,extra,D]

theorem outside (D:¬Pass n t c P):
    pick n (fun h=>t*h+c) (extra f P) (plus V)=(pick n (fun h=>t*h+c) f V).image some:=by
  unfold Pass at D
  ext i
  rw [pick,mem_filter]
  cases i <;>simp [plus,pick,extra,D]

theorem skip (C:FullCount m k f V) (P:Point):
    FullCount m k (extra f P) (V.image some):=by
  obtain ⟨κ,g,U,X,S⟩:=C
  refine ⟨κ,g,U,by rwa [card_image_of_injective _ (Option.some_injective _)],?_⟩
  intro t c
  have B:pick m (fun h=>t*h+c) (extra f P) (V.image some)=
      (pick m (fun h=>t*h+c) f V).image some:=by
    ext i
    rw [pick,mem_filter]
    cases i <;>simp [pick,extra]
  rw [B,card_image_of_injective _ (Option.some_injective _)]
  exact S t c

def Across (m n k:ℕ) (f:ι→Point) (V:Finset ι) :=
  ∀t c:ℤ,FullCount n k f (pick m (fun h=>t*h+c) f V)

def Pins (m n k:ℕ) (f:ι→Point) (V:Finset ι) :=
  ∀P,Hole n (m*k) f V P →
    ∃x y,Focus n (m*k) f V P x y ∧ FullCount m k f (pick n (fun h=>x*h+y) f V)

theorem shrink (A:Hole n k (extra f P) (plus V) Q) : Hole n k f V Q:=by
  intro x y D
  have T:=A _ _ D
  rw [plus_pick] at T
  omega

theorem transfer (A:Focus n k f V Q x y) (B:Hole n k (extra f P) (plus V) Q):
    Focus n k (extra f P) (plus V) Q x y :=
  ⟨B,A.2.1,fun R T=>A.2.2 R (shrink T)⟩

end Genuine

end Torus.Projection.Energy.Fill
