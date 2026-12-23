import TorusFiveArborTiltPlot
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Near
open Transversal Strips
variable {x y:ℤ} {i j:ι} {W:Finset ι}

open Torus.Pencil.Rows

variable [Fact p.Prime] {l:ι}

theorem threeSize {α:Type} [DecidableEq α] {i j l:α} (ij:i≠j) (il:i≠l) (jl:j≠l):
    ({i,j,l}:Finset α).card=3:=by
  simp [ij,il,jl]

theorem coincidence (H:Bound p f V) (hi:i∈V) (hj:j∈V) (hl:l∈V)
    (ij:i≠j) (il:i≠l) {t:ZMod p}
    (J:lane p f i-lane p f j=t*(digit p f i-digit p f j))
    (L:lane p f i-lane p f l=t*(digit p f i-digit p f l)):j=l:=by
  let c:=lane p f i-t*digit p f i
  let S:=V.filter fun j=>(f j).1 ≡ (t.val:ℤ)*(f j).2+(c.val:ℤ) [ZMOD p]
  have add (u) (hu:u∈V) (eq:lane p f i-lane p f u=t*(digit p f i-digit p f u)):u∈S:=by
    refine mem_filter.mpr ⟨hu,?_⟩
    rw [←ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    change lane p f u=t*digit p f u+(lane p f i-t*digit p f i)
    linear_combination -eq
  have E:({i,j,l}:Finset ι)⊆S:=by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨add _ hi (by simp),add _ hj J,add _ hl L⟩
  by_contra g
  have K:=(card_le_card E).trans (H t.val c.val)
  rw [threeSize ij il g] at K
  omega

theorem plotIn (H:Bound p f V) (big:p+2≤V.card) (diff:∃i∈V,∃j∈V,digit p f i≠digit p f j)
    (sub:W⊆V) (size:W.card=p+2) (many:3≤(univ.image (fun i:W=>digit p f i)).card):False:=by
  let y (i:W):=digit p f i
  let x (i:W):=lane p f i
  have R:Plot y x:=by
    refine ⟨by rw [Fintype.card_coe,size],many,?_,?_⟩
    · intro i j e h
      by_contra g
      have ne:i.val≠j.val:=fun q=>g (Subtype.ext q)
      have A:Bound (p^1) f V:=by simpa using H
      have K:=nearApart (Torus.Tree.prime p) (by decide:0<1) A
        (by rw [pow_one];omega) (sub i.2) (sub j.2) ne e (by
          obtain ⟨l,hl,r,hr,D⟩:=diff
          by_cases C:digit p f i=digit p f l
          · exact ⟨r,hr,C ▸ D⟩
          exact ⟨l,hl,C⟩)
      exact K.1 (by rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff];exact h)
    intro i j hj l hl e
    have ij:y i≠y j:=Ne.symm (mem_filter.mp hj).2
    have il:y i≠y l:=Ne.symm (mem_filter.mp hl).2
    apply Subtype.ext
    apply coincidence (t:=ray y x i j) H (sub i.2) (sub j.2) (sub l.2)
      (fun h=>ij (congrArg y (Subtype.ext h))) (fun h=>il (congrArg y (Subtype.ext h)))
    · exact (div_mul_cancel₀ _ (sub_ne_zero.mpr ij)).symm
    rw [e]
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr il)).symm
  exact R.impossible

#print axioms plotIn

end Near

end Torus.Projection
