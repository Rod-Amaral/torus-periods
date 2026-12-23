import TorusFiveArborBoxForce
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

theorem apart_iff (hm:0<m):
    Apart m f i j ↔ Nat.Coprime m ((f j).2-(f i).2).natAbs:=by
  constructor
  · intro E
    apply Nat.coprime_of_dvd
    intro p hp P B
    have D:(p:ℤ)∣(f j).2-(f i).2:=Int.natCast_dvd.mpr B
    apply E p (Nat.mem_primeFactors.mpr ⟨hp,P,hm.ne'⟩)
    exact congrArg ZMod.val ((ZMod.intCast_eq_intCast_iff ..).mpr (Int.modEq_iff_dvd.mpr D))
  intro E p H D
  have hp:=Nat.prime_of_mem_primeFactors H
  let :NeZero p:=⟨hp.ne_zero⟩
  have K:((f i).2:ZMod p)=(f j).2:=ZMod.val_injective p D
  have B:=Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp K))
  exact hp.not_dvd_one (E.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors H) B)

variable {T:Finset ι}

theorem apart_sheets (hm:0<m) (H:AffineTest m k f V) (J:Separates m f V)
    (X:i∈V) (B:T⊆V) (U:Sheet m f T) (I:i∉T) (Y:j∈T):Apart m f i j:=by
  let u:ℤ→ℤ:=fun _=>(f j).1
  have A:Local m u:=fun _ _ _ _ _=>.refl _
  obtain ⟨v,C,D,F⟩:=force hm H X A
  obtain ⟨z,Z⟩:=card_pos.mp (show 0<(pick m v f T).card by rw [U v C];omega)
  have L:=mem_filter.mp Z
  have M:z∈pick m v f V:=mem_filter.mpr ⟨B L.1,L.2⟩
  have E:Apart m f i z:=by
    intro p P e
    have eq:i=z:=(J p P).every hm C D M e
    exact I (eq.symm ▸ L.1)
  have K:j∈pick m u f T:=mem_filter.mpr ⟨Y,.refl _⟩
  have R:z∈pick m u f T:=mem_filter.mpr ⟨L.1,(mem_filter.mp ((F z E).mp M)).2⟩
  have eq:z=j:=card_le_one.mp (U u A).le _ R _ K
  rwa [←eq]

#print axioms apart_sheets

end Box

end Torus.Projection
