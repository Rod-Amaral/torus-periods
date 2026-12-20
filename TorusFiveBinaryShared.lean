import TorusFiveBinaryLabels

/-! A shared point occupies its label by itself. -/
namespace Torus.BinaryCases
open Finset
variable {p : ℕ}

theorem arc_bound (hp : p.Prime) (ho : 2 < p)
    {A : Finset (XY p)} (arc : Arc A) : A.card ≤ p+1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let e := (equivFin A).symm
  let f (i) : Point := ((e i).val.1.val,(e i).val.2.val)
  have project (i) : xy p (f i) = (e i).val := by simp [xy,f]
  have inj : Function.Injective (fun i => (e i).val) :=
    fun _ _ he => e.injective (Subtype.ext he)
  apply le_trans _ (plane_upper p hp ho)
  apply le_tau hp.pos
  refine ⟨f,fun i j l ij il jl => ?_⟩
  rw [plane_det hp,project,project,project]
  exact arc _ (e i).property _ (e j).property _ (e l).property
    (inj.ne ij) (inj.ne il) (inj.ne jl)

namespace Board
variable (D : Board p 2)

def SplitAt (r s : Bit) := ∃ x ∈ D.band r \ D.band s, ∃ y ∈ D.band r \ D.band s,
  D.code r x ≠ D.code r y

variable {D} {r s : Bit}

theorem at_most_four (rs : r ≠ s) (U : Finset (XY p))
    (sub : U ⊆ D.band r)
    (inj : ∀ x ∈ U, x ∉ D.band s → ∀ y ∈ U, y ∉ D.band s →
      D.code r x = D.code r y → x = y) : U.card ≤ 4 := by
  have good : Set.InjOn (D.code r) U := by
    intro x hx y hy eq
    by_cases a : x ∈ D.band s
    · exact shared_unique rs (sub hx) (sub hy) a eq
    by_cases b : y ∈ D.band s
    · exact (shared_unique rs (sub hy) (sub hx) b eq.symm).symm
    exact inj _ hx a _ hy b eq
  rw [← card_image_of_injOn good]
  exact le_trans (card_le_univ _) (by decide)

theorem at_most_two (rs : r ≠ s) (h : D.SplitAt r s) :
    (D.band r ∩ D.band s).card ≤ 2 := by
  obtain ⟨x,hx,y,hy,ne⟩ := h
  let T := D.band r ∩ D.band s
  have outside {z} (hz : z ∈ D.band r \ D.band s) : z ∉ T :=
    fun h => (mem_sdiff.mp hz).2 (mem_inter.mp h).2
  have xy : x ≠ y := fun e => ne (congrArg (D.code r) e)
  have count : (insert x (insert y T)).card ≤ 4 := by
    apply at_most_four (D:=D) rs
    · exact insert_subset (mem_sdiff.mp hx).1
        (insert_subset (mem_sdiff.mp hy).1 inter_subset_left)
    have dis (z) (hz : z ∈ insert x (insert y T)) (nz : z ∉ D.band s) : z = x ∨ z = y := by
      simp only [mem_insert] at hz
      exact hz.imp_right fun h => h.resolve_right fun a => nz (mem_inter.mp a).2
    intro u hu nu v hv nv eq
    rcases dis _ hu nu with rfl|rfl <;> rcases dis _ hv nv with rfl|rfl <;>
      first | rfl | exact absurd eq ne | exact absurd eq.symm ne
  rw [card_insert_of_notMem (by simp [xy,outside hx]),card_insert_of_notMem (outside hy)] at count
  change T.card ≤ 2
  omega

theorem private_arc (rs : r ≠ s) (nr : ¬ D.SplitAt r s) (ns : ¬ D.SplitAt s r) :
    Arc ((D.band r \ D.band s) ∪ (D.band s \ D.band r)) := by
  have pair {r s : Bit} (n : r ≠ s) (h : ¬ D.SplitAt r s)
      {x y z : XY p} (hx : x ∈ D.band r \ D.band s) (hy : y ∈ D.band r \ D.band s)
      (hz : z ∈ D.band s \ D.band r) (ne : x ≠ y) (line : det x y z = 0) : False :=
    h ⟨x,hx,y,hy,chord n (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 (mem_sdiff.mp hz).1 ne line⟩
  intro x hx y hy z hz xy xz yz e
  have yzx : det y z x = 0 := by unfold det at *; linear_combination e
  have zxy : det z x y = 0 := by unfold det at *; linear_combination e
  rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b <;>
    rcases mem_union.mp hz with c|c
  · exact D.band_arc r _ (mem_sdiff.mp a).1 _ (mem_sdiff.mp b).1 _ (mem_sdiff.mp c).1 xy xz yz e
  · exact pair rs nr a b c xy e
  · exact pair rs nr c a b xz.symm zxy
  · exact pair rs.symm ns b c a yz yzx
  · exact pair rs nr b c a yz yzx
  · exact pair rs.symm ns c a b xz.symm zxy
  · exact pair rs.symm ns a b c xy e
  exact D.band_arc s _ (mem_sdiff.mp a).1 _ (mem_sdiff.mp b).1 _ (mem_sdiff.mp c).1 xy xz yz e

#print axioms private_arc
#print axioms at_most_two
end Board
end Torus.BinaryCases
