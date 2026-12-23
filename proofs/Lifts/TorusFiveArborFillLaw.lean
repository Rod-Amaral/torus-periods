import TorusFiveArborFillTriangle
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


theorem many_iff (hm:0<m) : (∀k,Works m k d) ↔ Many m d := by
  refine ⟨?_,fun D=>D.works hm⟩
  intro K
  refine ⟨(K 2).four_bound hm,?_⟩
  intro p P L J
  let _:Fact p.Prime:=⟨P⟩
  obtain ⟨h,H⟩:=P.odd_of_ne_two L.ne'
  by_contra! R
  exact Triangle.obstruction (p:=p) (h:=h) H (by omega)
    (((K (h+1)).restrict hm J).lower (by omega))

theorem two_iff (hm:0<m) : Works m 2 d ↔ Two m d := by
  refine ⟨?_,fun D=>D.works hm⟩
  intro K
  refine ⟨K.four_bound hm,?_⟩
  intro p P L J
  by_contra! R
  have E:Works p 2 (p-1):=(K.restrict hm J).lower (by omega)
  by_cases Z:p=3
  · subst p
    have _:Fact (Nat.Prime 3):=⟨by decide⟩
    exact Triangle.obstruction (p:=3) (h:=1) rfl (by decide) E
  exact oval P (by omega) E

def Complete (m k d:ℕ) :=
  ∀(α:Type) (f:α→Point) (V:Finset α),Abundant m k d f V →
    ∃(κ:Type) (g:κ→Point) (U:Finset κ), V.card+U.card=m*k ∧
      ∀u:ℤ→ℤ,Local m u → (pick m u f V).card+(pick m u g U).card=k

theorem complete_iff (hm:0<m) : Complete m k d ↔ Works m k d :=by
  constructor
  · intro H α f V A L
    obtain ⟨κ,g,U,W,S⟩:=H α f V A
    obtain ⟨i,I⟩:=card_pos.mp (by omega:0<U.card)
    refine ⟨g i,?_⟩
    intro t c B
    have C:=S (fun y=>t*y+c) (fun _ _ _ _ K=>(K.mul_left _).add_right _)
    have G:0<(pick m (fun y=>t*y+c) g U).card:=card_pos.mpr ⟨i,mem_filter.mpr ⟨I,B⟩⟩
    omega
  intro H α f V A
  obtain ⟨κ,g,U,W,_,S⟩:=H.finish hm A
  exact ⟨κ,g,U,W,fun _ L=>S.every hm L⟩

theorem all_limits (hm:0<m) : (∀k,Complete m k d) ↔ Many m d:=by
  simp_rw [complete_iff hm,many_iff hm]

theorem limit_two (hm:0<m) : Complete m 2 d ↔ Two m d:=
  (complete_iff hm).trans (two_iff hm)

end Torus.Projection.Energy.Fill
