import TorusFiveArborTiltInherit
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
open Transversal Strips Paired
variable [Fact p.Prime] {W:Finset ι} {u:ℤ→ℤ} {i j l:ι}
local notation "F" => ZMod p

variable [Fintype ι]

theorem fromCap (hm:0<m) (co:(m*n).Coprime p)
    (H:Cap (m*p) (n*p^2) f) (size:Fintype.card ι=2*(m*p)):
    Pattern m p f univ:=by
  have K:(m*n).Coprime (p*p^2):=co.mul_right (co.pow_right 2)
  have J (t c:ℤ):safe p (p^2) f (pick m (fun y=>t*y+c) f univ):=by
    intro i hi j hj l hl ij il jl L
    have E {i:ι} (h:i∈pick m (fun y=>t*y+c) f univ):readout (t:ZMod m) (f i)=c:=by
      simp only [pick,mem_filter,←ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_mul,
        readout,col,low,sub_eq_iff_eq_add',mem_univ,true_and] at h ⊢
      exact h
    exact H i j l ij il jl ((Torus.split K _ _ _).mpr ⟨vertical_line hm
      ((E hj).trans (E hi).symm) ((E hl).trans (E hi).symm),L⟩)
  have B (t c:ℤ):(pick m (fun y=>t*y+c) f univ).card≤p*2:=
    Energy.bound_sum (Tree.prime p).pos ((J t c).bound (Tree.prime p).pos)
  intro t c
  refine ⟨le_antisymm (B t c) ?_,J t c⟩
  have E:m*(p*2)≤(univ:Finset ι).card+0:=by rw [card_univ,size];exact le_of_eq (by ring)
  exact Energy.lower_bound hm (fun y=>t*y+c) E (fun b=>by simp only [add_assoc];exact B t (c+b))

/-- The selected points themselves form a maximum cap on the prime
    rectangle, even for nonlinear selections. -/
theorem nonlinear_cap (hm:0<m) (big:5≤p) (co:(m*n).Coprime p)
    (H:Cap (m*p) (n*p^2) f) (size:Fintype.card ι=2*(m*p))
    (U:Local m u):
    (pick m u f univ).card=2*p ∧
      Cap p (p^2) (fun i:↥(pick m u f univ)=>f i):=by
  have T:=fromCap hm co H size
  refine ⟨?_,?_⟩
  · rw [mul_comm]
    exact AffineTest.every hm (fun t c=>(T t c).1) U
  have G:=T.safeEvery hm big (co.of_dvd_left (dvd_mul_right _ _)) U
  intro i j k ij ik jk L
  exact G _ i.property _ j.property _ k.property
    (fun e=>ij (Subtype.ext e)) (fun e=>ik (Subtype.ext e)) (fun e=>jk (Subtype.ext e)) L

#print axioms nonlinear_cap

end Rigid

end Torus.Projection
