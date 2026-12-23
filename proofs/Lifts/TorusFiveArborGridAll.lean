import TorusFiveArborGrid729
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

theorem omissions (H:Cap (3^(m+2)) (3^(m+2)) G) (t:ℤ):
    (∃u<(3^(m+2):ℕ),∀i:ι,¬(G i).1+t*(G i).2≡u [ZMOD (3^(m+2):ℕ)]) ∧
    (∃u<(3^(m+2):ℕ),∀i:ι,¬(G i).2+t*(G i).1≡u [ZMOD (3^(m+2):ℕ)]):=by
  have P {F:ι→Point} (B:Cap (3^(m+2)) (3^(m+2)) F):
      ∃u<(3^(m+2):ℕ),∀i:ι,¬(F i).1+t*(F i).2≡u [ZMOD (3^(m+2):ℕ)]:=by
    apply omitted (G:=fun i=>Torus.Compression.SectionLine.skew t (F i))
    intro i j k ij ik jk L
    exact B i j k ij ik jk ((skew_line (dvd_mul_left _ t)).mp L)
  refine ⟨P H,P (F:=fun i=>((G i).2,(G i).1)) ?_⟩
  intro i j k ij ik jk
  rintro ⟨a,b,c,d,T,U,V,W⟩
  exact H i j k ij ik jk ⟨a,b,d,c,U,T,W,V⟩

theorem repeated_projection [Fintype ι] {F:ι→ℤ}
    (N:3^(m+2)≤Fintype.card ι)
    (Q:∃u<(3^(m+2):ℕ),∀i:ι,¬F i≡u [ZMOD (3^(m+2):ℕ)]):
    ∃i j:ι,i≠j ∧ F i≡F j [ZMOD (3^(m+2):ℕ)]:=by
  obtain ⟨u,_,T⟩:=Q
  let f:=fun i:ι=>(F i:ZMod (3^(m+2)))
  by_contra! R
  have I:Function.Injective f:=fun i j E=>Classical.byContradiction
    fun D=>R _ _ D ((ZMod.intCast_eq_intCast_iff _ _ _).mp E)
  have V:univ.image f⊂univ:=by
    apply (ssubset_iff_of_subset (subset_univ _)).mpr
    refine ⟨(u:ZMod (3^(m+2))),mem_univ _,?_⟩
    intro W
    obtain ⟨i,_,B⟩:=mem_image.mp W
    apply T i
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
    exact B
  have C:=card_lt_card V
  rw [card_image_of_injective _ I,card_univ,card_univ,ZMod.card] at C
  omega

theorem all_projections [Fintype ι] (H:Cap (3^(m+2)) (3^(m+2)) G)
    (N:3^(m+2)≤Fintype.card ι) (t:ℤ):
    (∃i j:ι,i≠j ∧ (G i).1+t*(G i).2≡(G j).1+t*(G j).2 [ZMOD (3^(m+2):ℕ)]) ∧
    (∃i j:ι,i≠j ∧ (G i).2+t*(G i).1≡(G j).2+t*(G j).1 [ZMOD (3^(m+2):ℕ)]):=by
  exact ⟨repeated_projection (F:=fun i=>(G i).1+t*(G i).2) N (omissions H t).1,
    repeated_projection (F:=fun i=>(G i).2+t*(G i).1) N (omissions H t).2⟩

end Grid

end Three

end Last

end Torus.Chain.Canopy
