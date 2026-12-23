import TorusFiveArborBoxLayers
import TorusFiveArborTiltSafe
import TorusFiveSheetFibers
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

open Transversal Strips Pencil

theorem single_digit [Fact p.Prime] (ha:0<a)
    (A:safe (p^a) (p^heightIndex p a) f V) (size:V.card=2*p^a)
    (I:i∈V) (J:j∈V)
    (X:(f i).1 ≡ (f j).1 [ZMOD ↑(p^a:ℕ)]) (Y:label f p i=label f p j):i=j:=by
  let e:= (equivFinOfCardEq size).symm
  have K:Cap (p^a) (p^heightIndex p a) (fun u:Fin (2*p^a)=>f (e u)):=by
    intro u v w uv uw vw
    have inj:Function.Injective (fun x=> (e x).val):=Subtype.val_injective.comp e.injective
    exact A _ (e u).property _ (e v).property _ (e w).property (inj.ne uv) (inj.ne uw) (inj.ne vw)
  have E:=Sheets.unique ha K (i:=e.symm ⟨i,I⟩) (j:=e.symm ⟨j,J⟩)
  simp only [Equiv.apply_symm_apply] at E
  have Z:=E ((ZMod.intCast_eq_intCast_iff ..).mpr X) (ZMod.val_injective p Y)
  exact congrArg Subtype.val (e.symm.injective Z)

theorem shear (H:safe m n f V) (D:m∣n) (t:ℤ):
    safe m n (fun i=>((f i).1-t*(f i).2,(f i).2)) V:=by
  intro i I j J l L ij il jl
  rintro ⟨r,s,a,b,X,Y,U,W⟩
  apply H _ I _ J _ L ij il jl
  have K:=Int.natCast_dvd_natCast.mpr D
  refine ⟨r,s,a+t*b,b,?_,Y,?_,W⟩
  · convert X.add ((Y.of_dvd K).mul_left t) using 1 <;> ring
  convert U.add ((W.of_dvd K).mul_left t) using 1 <;> ring

variable [Fintype ι]

theorem separated_factor [Fact p.Prime] (ha:0<a) (hm:0<m) (co:(m*n).Coprime p)
    (H:Cap (m*p^a) (n*p^heightIndex p a) f) (size:Fintype.card ι=2*(m*p^a)):
    Columnar (m*p^a) f univ (label f p):=by
  have K:(m*n).Coprime (p^a*p^heightIndex p a):=(co.pow_right a).mul_right (co.pow_right _)
  have J (t c:ℤ):safe (p^a) (p^heightIndex p a) f (pick m (fun y=>t*y+c) f univ):=by
    intro i hi j hj l hl ij il jl L
    have E {i:ι} (h:i∈pick m (fun y=>t*y+c) f univ):readout (t:ZMod m) (f i)=c:=by
      simp only [pick,mem_filter,←ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_mul,
        readout,col,low,sub_eq_iff_eq_add',mem_univ,true_and] at h ⊢
      exact h
    exact H i j l ij il jl ((Torus.split K _ _ _).mpr ⟨vertical_line hm
      ((E hj).trans (E hi).symm) ((E hl).trans (E hi).symm),L⟩)
  have B (t c:ℤ):(pick m (fun y=>t*y+c) f univ).card≤p^a*2:=
    Energy.bound_sum (Nat.pow_pos (Tree.prime p).pos) ((J t c).bound (Nat.pow_pos (Tree.prime p).pos))
  have C (t c:ℤ):(pick m (fun y=>t*y+c) f univ).card=2*p^a:=by
    rw [mul_comm]
    have E:m*(p^a*2)≤(univ:Finset ι).card+0:=by rw [card_univ,size];exact le_of_eq (by ring)
    exact le_antisymm (B t c) (Energy.lower_bound hm (fun y=>t*y+c) E
      (fun b=>by simp only [add_assoc];exact B t (c+b)))
  intro t c i hi j hj D
  have L {x:ι} (hx:x∈pick (m*p^a) (fun y=>t*y+c) f univ):
      x∈pick m (fun y=>t*y+c) f univ ∧ (f x).1 ≡ t*(f x).2+c [ZMOD ↑(p^a:ℕ)]:=by
    have Z:=(mem_filter.mp hx).2
    exact ⟨mem_filter.mpr ⟨mem_univ _,Z.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _))⟩,
      Z.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _))⟩
  have P {x:ι} (hx:x∈pick (m*p^a) (fun y=>t*y+c) f univ):
      (f x).1-t*(f x).2 ≡ c [ZMOD ↑(p^a:ℕ)]:=by
    simpa using (L hx).2.sub_right (t*(f x).2)
  exact single_digit ha (shear (J t c) (pow_dvd_pow _ (index_le p ha)) t)
    (C t c) (L hi).1 (L hj).1 ((P hi).trans (P hj).symm) D

#print axioms separated_factor

end Box

end Torus.Projection
