import TorusFiveArborFillPrime
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


noncomputable def plus (V:Finset ι) : Finset (Option ι):=insert none (V.image some)

theorem plus_card (V:Finset ι) : (plus V).card=V.card+1:=by
  rw [plus,card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective _)]

theorem plus_pick (m:ℕ) (u:ℤ→ℤ) (f:ι→Point) (V:Finset ι) (P:Point) :
    (pick m u (extra f P) (plus V)).card=(pick m u f V).card+
      if P.1≡u P.2 [ZMOD m] then 1 else 0 :=by
  by_cases Q:P.1≡u P.2 [ZMOD m]
  · have K:pick m u (extra f P) (plus V)=insert none ((pick m u f V).image some):=by
      ext x
      rw [pick,mem_filter]
      cases x <;>simp [pick,mem_filter,extra,plus,Q]
    rw [K,card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective _),
      ite_eq_left Q]
  have K:pick m u (extra f P) (plus V)=(pick m u f V).image some:=by
    ext x
    rw [pick,mem_filter]
    cases x <;>simp [pick,mem_filter,extra,plus,Q]
  rw [K,card_image_of_injective _ (Option.some_injective _),ite_eq_right Q,add_zero]

theorem Hole.add (H:Abundant m k d f V) (J:Hole m k f V P) :
    Abundant m k d (extra f P) (plus V) :=by
  constructor
  · intro t c
    rw [plus_pick]
    split
    · rename_i W
      exact J _ _ W
    simpa using H.1 t c
  rw [plus_card]
  exact H.2.trans (Nat.add_le_add_right (Nat.le_succ _) d)

def Supplied (m k:ℕ) (f:ι→Point) (V:Finset ι) (g:κ→Point) (U:Finset κ) :=
  ∀t c:ℤ, (pick m (fun y=>t*y+c) f V).card + (pick m (fun y=>t*y+c) g U).card=k

theorem Repairable.complete (R:Repairable m d) (hm:0<m) (H:Abundant m k d f V)
    (J:V.card+b=m*k) : ∃(κ:Type) (g:κ→Point) (U:Finset κ),U.card=b ∧ Supplied m k f V g U :=by
  induction b generalizing ι with
  | zero=>
    refine ⟨Unit,fun _=>(0,0),∅,card_empty,?_⟩
    intro t c
    have X:=H.1 t c
    have Y:=(short (t:=t) (c:=c) hm H.1).mt (by omega)
    rw [show pick m _ (fun _:Unit=>((0,0):Point)) ∅=∅ from filter_empty _,card_empty]
    omega
  | succ b ih=>
    obtain ⟨P,G⟩:=R _ _ f V H (by omega)
    obtain ⟨κ,g,U,W,A⟩:=ih (G.add H) (by rw [plus_card];omega)
    refine ⟨Option κ,extra g P,plus U,by rw [plus_card,W],?_⟩
    intro t c
    have Z:=A t c
    rw [plus_pick] at Z ⊢
    omega

end Torus.Projection.Energy.Fill
