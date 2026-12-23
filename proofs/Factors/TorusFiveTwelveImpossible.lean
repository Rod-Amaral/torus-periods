import TorusFiveTwelveMono

/-! No twenty-four points on the 12 by 72 torus. -/
namespace Torus.Twelve
open Finset Tall BinaryCases.Six
variable {B : Board} {r : K} {s : Par} {z : K}

noncomputable def Board.slice (T : Board) (p : Par) (l : Form) (c : K) : Finset I := by
  classical
  exact univ.filter (fun i => T.on i p l.1 l.2 ∧ T.z i = c)

theorem Board.mem_slice {i : I} {l : Form} :
    i ∈ B.slice s l z ↔ B.on i s l.1 l.2 ∧ B.z i = z := by
  classical
  simp [Board.slice]

theorem Board.slice_card (T : Board) (p : Par) (l : Form) (c : K) :
    (T.slice p l c).card ≤ 4 := by
  let S := T.slice p l c
  let e := (equivFin S).symm
  have inj : Function.Injective (fun i => (e i).val) := fun _ _ he => e.injective (Subtype.ext he)
  have mem (i) := Board.mem_slice.mp (e i).property
  apply le_trans _ (plane_upper 3 (by decide) (by decide))
  apply le_tau (by decide)
  refine ⟨fun i => shrink (T.f (e i)),?_⟩
  intro i j k ij ik jk line
  exact T.avoid (inj.ne ij) (inj.ne ik) (inj.ne jk)
    (T.on_line (mem i).1 (mem j).1 (mem k).1)
    (restore ((mem j).2.trans (mem i).2.symm) ((mem k).2.trans (mem i).2.symm) line)

theorem Graph.two (A : Graph B r s) (ha : A.mono z) {l : Form} (h : crosses A.form l) :
    1 < (part (B.slice s l z) B.r r).card := by
  obtain ⟨x,y,ne,hx,hy⟩ := pair_if_cross A.form l h
  have mem (t : H) (ht : hit A.form l t) : A.idx t ∈ part (B.slice s l z) B.r r :=
    mem_part.mpr ⟨Board.mem_slice.mpr ⟨A.on_hit ht,ha t⟩,A.row t⟩
  exact Finset.one_lt_card.mpr ⟨_,mem x hx,_,mem y hy,A.inj.ne ne⟩

theorem no_common (A : Graph B 0 s) (D : Graph B 1 s) (E : Graph B 2 s)
    (ha : A.mono z) (hd : D.mono z) (he : E.mono z) (h : common A.form D.form E.form) :
    False := by
  obtain ⟨l,h0,h1,h2⟩ := h
  have low0 := A.two ha h0
  have low1 := D.two hd h1
  have low2 := E.two he h2
  have upper := B.slice_card s l z
  have total := Average.total (B.slice s l z) B.r
  rw [show (univ : Finset K) = {0,1,2} by decide,sum_insert (by decide),
    sum_insert (by decide),sum_singleton] at total
  omega

theorem no_mono (A : Graph B 0 s) (ha : A.mono z) : False := by
  obtain ⟨D⟩ := B.graph 1 s
  obtain ⟨E⟩ := B.graph 2 s
  have hd := A.spread D (by decide) ha
  have he := A.spread E (by decide) ha
  rcases alternatives A.form D.form E.form with h|h|h|h
  · exact no_common A D E ha hd he h
  · exact A.no_through D E (by decide) (by decide) ha hd he h
  · exact D.no_through A E (by decide) (by decide) hd ha he h
  exact E.no_through A D (by decide) (by decide) he ha hd h

theorem impossible (T : Board) : False := by
  obtain ⟨A⟩ := T.graph 0 0
  obtain ⟨D⟩ := T.graph 0 1
  rcases T.monochrome_pair A D with ⟨c,h⟩|⟨c,h⟩
  · exact no_mono (z:=c) A h
  exact no_mono (z:=c) D h

theorem no72 : ¬ HasCap 12 72 24 := by
  rintro ⟨f,cap⟩
  exact impossible ⟨f,cap⟩

#print axioms no72
end Torus.Twelve
