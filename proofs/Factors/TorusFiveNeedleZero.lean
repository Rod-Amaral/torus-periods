import TorusFiveNeedleArray

/-! A set of p+2 affine points with only horizontal triples. -/
namespace Torus.Needle
open Finset Polynomial Torus.Tree
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
open Torus.Pencil (h factors cut homogeneous wr wr_sum integrate)
variable {x y : ι → ZMod p}


theorem ArraySet.short (A:ArraySet x y) {v} (hv:v∈univ.image y) : (fiber y v).card<p := by
  classical
  obtain ⟨a,ma,b,mb,ab⟩ := one_lt_card.mp
    (show 1<((univ.image y).erase v).card by rw [card_erase_of_mem hv];have := A.rows;omega)
  obtain ⟨av,ai⟩ := mem_erase.mp ma
  obtain ⟨bv,bi⟩ := mem_erase.mp mb
  have dj : Disjoint (fiber y a) (fiber y b) := disjoint_left.mpr fun i ia ib =>
    ab ((mem_filter.mp ia).2.symm.trans (mem_filter.mp ib).2)
  have incl : fiber y a ∪ fiber y b ⊆ rest y v := by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with r|r
    · exact (mem_filter.mp r).2.symm ▸ av
    · exact (mem_filter.mp r).2.symm ▸ bv
  have e := card_le_card incl
  rw [card_union_of_disjoint dj] at e
  have := A.two ai
  have := A.two bi
  have := sizes y v
  have := A.size
  omega

theorem ArraySet.vanish (A:ArraySet x y) {v} (hv:v∈univ.image y) :
    h (rest y v) (fun i => (v-y i)⁻¹) ((fiber y v).card-1) = 0 := by
  let s := rest y v
  let a (i) := (v-y i)⁻¹
  let b (i) := -a i*x i
  let n := (fiber y v).card-1
  have cn := sizes y v
  have fp := A.two hv
  have sm := A.short hv
  have sz := A.size
  have hn : n < p-1 := by unfold n;omega
  obtain ⟨P,hP,cP,eP⟩ := homogeneous s a b n (by omega)
  have roots (i : ι) (hi : i ∈ fiber y v) : eval (x i) P = 0 := by
    have ex := (mem_filter.mp hi).2
    have eq : s = rest y (y i) := by unfold s;rw [ex]
    let g (j:ι) := a j*x i+b j
    have gi (j) : g j = leanSlope x y i j := by
      unfold g a b leanSlope
      rw [ex];ring
    have ig : Set.InjOn g ↑s := by
      intro j hj l hl he
      rw [gi,gi] at he
      exact A.distinct i (eq ▸ hj) (eq ▸ hl) he
    rw [eP]
    exact empty_coeff s g ig (by unfold n s;omega) hn
  have zero := P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (f:=fun i : ↥(fiber y v) => x i.val)
    (fun i j he => Subtype.ext (A.horizontal v i.property j.property he))
    (fun i => roots i i.property) (by rw [Fintype.card_coe]; unfold n at hP; omega)
  rw [zero,coeff_zero] at cP
  exact cP.symm

#print axioms ArraySet.vanish
end
end Torus.Needle
