import TorusFiveArborPlateFinish
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

namespace Grid
variable {Y:ℕ→ZMod 3} {D E R S₁ T₁ W:ZMod 3}

open Torus.Compression.SectionLine Torus.Compression.SquareNine
variable {g:ℕ→ℤ} {q:ℕ} {ι:Type} {G:ι→Point}

theorem section_limit (P:0<a) (Q:0<b) {t X Y:ℤ} (D:((a*27:ℕ):ℤ)∣t*27)
    (H:Cap (a*27) (b*27) G) (U:Finset ι) (I:∀i∈U,Inside a b t X Y (G i)):U.card≤21:=by
  let e:=U.equivFin.symm
  have K:Section a b 27 27 t X Y U.card:=by
    refine ⟨fun i=>G (e i).val,?_,fun i=>I _ (e i).property⟩
    exact fun i j k ij ik jk=>H _ _ _
      (fun Z=>ij (e.injective (Subtype.ext Z))) (fun Z=>ik (e.injective (Subtype.ext Z)))
      (fun Z=>jk (e.injective (Subtype.ext Z)))
  exact (Torus.le_tau (by decide:0<27) ((section_iff P Q (by simpa using D)).mp K)).trans
    Plate.square_bound

theorem fiber_limit (H:Feasible 3 (a+3) (b+1+3) z) (X:x<3^a) (Y:ℤ):
    ((range 27).filter fun u=>z (x+3^a*u)≡Y [ZMOD (3:ℤ)^b]).card≤21:=by
  let U:=(range 27).filter fun u=>z (x+3^a*u)≡Y [ZMOD (3:ℤ)^b]
  have B (i:U):x+3^a*i.val<3^(a+3):=by
    rw [add_comm a]
    exact spread_in X (mem_range.mp (mem_filter.mp i.property).1)
  have D {i j:U} (N:i≠j):x+3^a*i.val≠x+3^a*j.val:=by
    exact fun V=>N (Subtype.ext (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel V)))
  let f:=fun i:U=>pt 3 z (x+3^a*i.val)
  have T:Cap (3^a*27) (3^(b+1)*27) f:=by
    rw [show (27:ℕ)=3^3 by decide,←pow_add,←pow_add]
    exact fun i j k ij ik jk=>H.free _ (B i) _ (B j) _ (B k) (D ij) (D ik) (D jk)
  have L (i:U) (_:i∈univ):Inside (3^a) (3^(b+1)) 0 x (3*Y) (f i):=by
    obtain ⟨r,R⟩:=Int.modEq_iff_dvd.mp (mem_filter.mp i.property).2.symm
    refine ⟨r,?_,?_⟩
    · simp only [f,pt,pow_succ',Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat]
      linear_combination 3*R
    simp [f,pt]
  simpa only [card_univ,Fintype.card_coe] using
    section_limit (by positivity) (by positivity) (by simp) T univ L

theorem fiber729 (H:Feasible 3 6 14 z) (X:x<27) (Y:ℤ):
    ((range 27).filter fun u=>z (x+27*u)≡Y [ZMOD (3:ℤ)^10]).card≤21:=
  fiber_limit (a:=3) (b:=10) H X Y

end Grid

end Three

end Last

end Torus.Chain.Canopy
