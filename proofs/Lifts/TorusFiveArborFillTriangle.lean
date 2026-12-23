import TorusFiveArborFillKeep
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}

namespace Triangle
open Polynomial
noncomputable section
variable [Fact p.Prime] {h:ℕ} {S:Finset (ZMod p)} {z:ZMod p}
local notation "F" => ZMod p


def entry (p:ℕ) (z:ZMod p×ZMod p) : Point := (z.2.val,z.1.val)

theorem readout {y u:F} : Pass p t c (entry p (y,u)) ↔ u=(t:F)*y+c :=by
  simp only [Pass,entry,←ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,ZMod.natCast_zmod_val]

theorem Choice.valid (D:Choice h S) (H:p=2*h+1):
    Bound p (h+1) (entry p) (keep S h) := by
  intro t c
  obtain ⟨y,Y,N⟩:=D.skip H t c
  have K (z:F×F) (I:z∈pick p (fun v=>t*v+c) (entry p) (keep S h)):
      z.1∈S.erase y ∧ z.2=(t:F)*z.1+c:=by
    rcases z with ⟨v,u⟩
    obtain ⟨A,B⟩:=mem_filter.mp I
    have E:u=(t:F)*v+c:=readout.mp B
    refine ⟨mem_erase.mpr ⟨?_,(mem.mp A).1⟩,E⟩
    change v≠y
    intro W
    rw [E,W] at A
    exact N A
  have Z:(S.erase y).card=h+1:=by rw [card_erase_of_mem Y,D.1];omega
  rw [←Z]
  apply card_le_card_of_injOn Prod.fst (fun _ I=>(K _ I).1)
  intro x X z Z V
  exact Prod.ext V ((K _ X).2.trans (by rw [V,(K _ Z).2]))

theorem obstruction (H:p=2*h+1) (L:0<h):¬Works p (h+1) (h+1):=by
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

end
end Triangle

end Torus.Projection.Energy.Fill
