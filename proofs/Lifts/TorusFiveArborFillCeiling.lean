import TorusFiveArborFillSafe
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}

theorem Safe.oval (hp:p.Prime) (L:3<p) : ¬Safe p 2 (p-1) := by
  intro A
  have K:=tau_spec hp.pos hp.pos
  rw [Torus.plane p hp (by omega)] at K
  obtain ⟨f,H⟩:=K
  have B:Abundant p 2 (p-1) f univ:=⟨Near.fromCap hp.pos H,
    by rw [card_univ,Fintype.card_fin];omega⟩
  have C:=A.occupied hp B
  have J:=horizontal hp H
  rw [Fintype.card_fin] at J
  omega

theorem Safe.four : ¬Safe 4 2 2:=by
  intro A
  have L:Local 4 (fun v=>1-v*v):=by
    intro m _ x y Q
    exact (Int.ModEq.refl _).sub (Q.mul Q)
  have D:Abundant 4 2 2 six univ:=⟨six_ok,by rw [card_univ,Fintype.card_fin]⟩
  exact (by decide +kernel : ¬(pick 4 (fun v=>1-v*v) six univ).card≤2)
    (A _ _ _ D _ L)

theorem Safe.four_bound (hm:0<m) (H:Safe m 2 d) (D:4∣m) : d≤1:=by
  by_contra! L
  exact Safe.four ((H.restrict hm D).lower L)


namespace Triangle
open Polynomial
variable [Fact p.Prime] {h:ℕ}
local notation "F" => ZMod p

theorem safe_obstruction (H:p=2*h+1) (L:0<h):¬Safe p (h+1) (h+1):=by
  intro A
  obtain ⟨S,D⟩:=choice H L
  have T:Abundant p (h+1) (h+1) (entry p) (keep S h):=⟨D.valid H,(D.count H).ge⟩
  have B:=A.occupied (Fact.out (p:=p.Prime)) T
  have K:S⊆occupied p (entry p) (keep S h):=by
    intro z Z
    obtain ⟨u,U,V⟩:=some_sign H L z
    refine mem_image.mpr ⟨(z,u),mem.mpr ⟨Z,(mem_erase.mp U).1,V.symm⟩,?_⟩
    simp [entry]
  have M:=(card_le_card K).trans B
  rw [D.1] at M
  omega

end Triangle
theorem safe_many (hm:0<m) : (∀k,Safe m k d) ↔ Many m d := by
  refine ⟨?_,fun D k=>(D.works hm k).safe hm⟩
  intro K
  refine ⟨(K 2).four_bound hm,?_⟩
  intro p P L J
  let _:Fact p.Prime:=⟨P⟩
  obtain ⟨h,H⟩:=P.odd_of_ne_two L.ne'
  by_contra! R
  exact Triangle.safe_obstruction (p:=p) (h:=h) H (by omega)
    (((K (h+1)).restrict hm J).lower (by omega))

theorem safe_two (hm:0<m) : Safe m 2 d ↔ Two m d := by
  refine ⟨?_,fun D=>D.works hm |>.safe hm⟩
  intro K
  refine ⟨K.four_bound hm,?_⟩
  intro p P L J
  by_contra! R
  have E:Safe p 2 (p-1):=(K.restrict hm J).lower (by omega)
  by_cases Z:p=3
  · subst p
    have _:Fact (Nat.Prime 3):=⟨by decide⟩
    exact Triangle.safe_obstruction (p:=3) (h:=1) rfl (by decide) E
  exact Safe.oval P (by omega) E


end Torus.Projection.Energy.Fill
