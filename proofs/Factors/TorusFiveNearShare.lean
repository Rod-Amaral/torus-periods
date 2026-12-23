import TorusFiveNearKept
namespace Torus.Near
open Finset Tall Average TangentProof
open scoped Classical
variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S:Finset (XY p)} {V:Finset I}

open Ovals
omit [Fact p.Prime] in
theorem all_common {m n t:ℕ} (hp : p.Prime)
    (co : Nat.Coprime (m*n) (p*p)) {ι : Type} (f : ι → Point)
    (cap : Cap (m*p) (n*p) f)
    (S : Finset (XY p)) (hc : S.card = t)
    (common : ∀ z ∈ S, ∀ x : Fin m,
       ∃ i, (f i).1 ≡ (x.val:ℤ) [ZMOD (m:ℕ)] ∧ xy p (f i) = z) :
    Labels m n (t) := by
  let e := (Finset.equivFinOfCardEq hc).symm
  have rep (i : Fin (t)) (x : Fin m) := common _ (e i).property x
  choose pick row proj using rep
  have inj (i j : Fin (t)) (x y : Fin m) (h : pick i x = pick j y) : i = j ∧ x = y := by
    constructor
    · apply e.injective
      apply Subtype.ext
      rw [← proj i x, h, proj j y]
    · have hxy := (row i x).symm
      rw [h] at hxy
      exact Fin.ext ((Int.natCast_modEq_iff.mp (hxy.trans (row j y))).eq_of_lt_of_lt x.isLt y.isLt)
  let g (i : Fin (t) × Fin m) := pick i.1 i.2
  have ig : Function.Injective g := fun i j he => Prod.ext (inj _ _ _ _ he).1 (inj _ _ _ _ he).2
  refine ⟨fun i => f (g i),?_⟩
  intro i j l ij il jl line
  have bad : det (e i.1).val (e j.1).val (e l.1).val ≠ 0 := by
    intro he
    apply cap _ _ _ (ig.ne ij) (ig.ne il) (ig.ne jl)
    refine (split co _ _ _).mpr ⟨line,?_⟩
    rw [plane_det hp]
    simp only [g,proj]
    exact he
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> apply bad <;> rw [eq] <;> simp [det]
  ring



theorem Grid.kept_labels (h:Grid q p k d f) (wide:Wide q p d)
    {x:Q} (full:(scene p f x).card=p+1) : Labels q (q^k) (p+1-d) := by
  obtain ⟨T,large,hs⟩ := h.kept wide full
  apply Labels.mono (t:=T.card) _ (by omega)
  apply all_common (Tree.prime p) h.co f h.cap T rfl
  intro z hz i
  obtain ⟨l,hl,e⟩ := mem_image.mp (hs (i.val:Q) hz)
  refine ⟨l,?_,e⟩
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
  exact (mem_part.mp hl).2

#print axioms Grid.kept_labels
end Torus.Near
