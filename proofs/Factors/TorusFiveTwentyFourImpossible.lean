import TorusFiveTwentyFourSplit

/-! No 48-point set at height 288. -/
namespace Torus.TwentyFour
open Finset Tall
variable {B : Board} {r r' r'' : K} {s : Par}

theorem Graph.not_shared (A : Graph B r s) (ha : A.mono)
    (all : ∀ a : K, ∃ D : Graph B a s, A.tag=D.tag) : False := by
  let b := A.ray 1 0
  let S := univ.filter (fun i => B.par i=s ∧ B.ray 1 i=b)
  have ht : low (1:H)=1 := by decide
  have hb : low b=A.tag := A.line_tag ht _
  have mem {a : K} (D : Graph B a s) (x) (hx : D.ray 1 x=b) : D.idx x ∈ S :=
    mem_filter.mpr ⟨mem_univ _,D.par _,(D.board_ray 1 x).trans hx⟩
  have two (a : K) : 2 ≤ (part S B.r a).card := by
    obtain ⟨D,same⟩ := all a
    obtain ⟨x,y,ne,hx,hy⟩ := D.meets ht (hb.trans same)
    exact one_lt_card.mpr ⟨_,mem_part.mpr ⟨mem D x hx,D.row _⟩,
      _,mem_part.mpr ⟨mem D y hy,D.row _⟩,D.inj.ne ne⟩
  have cap (n) (e : Fin n ≃ ↥S) : Cap 3 9 (fun j => B.f (e j)) := by
    have inj : Function.Injective (fun j => (e j).val) := fun _ _ he => e.injective (Subtype.ext he)
    have m (j) := (mem_filter.mp (e j).property).2
    intro i j k ij ik jk h
    exact B.avoid (inj.ne ij) (inj.ne ik) (inj.ne jk)
      (Board.ray_line 1 (m i).1 (m j).1 (m k).1 ((m j).2.trans (m i).2.symm)
        ((m k).2.trans (m i).2.symm)) h
  have size : S.card=6 := by
    apply le_antisymm (row_bound (by decide : 0<3) ⟨_,cap _ (equivFin S).symm⟩)
    have h := Finset.sum_le_sum (s:=univ) (fun a _ => two a)
    rw [Average.total] at h
    simpa [K,ZMod.card] using h
  let e := (equivFinOfCardEq size).symm
  obtain ⟨x,y,ne,hx,hy⟩ := A.meets ht hb
  obtain ⟨u,hu⟩ := e.surjective ⟨_,mem A x hx⟩
  obtain ⟨v,hv⟩ := e.surjective ⟨_,mem A y hy⟩
  have ix : (e u).val = A.idx x := congrArg Subtype.val hu
  have iy : (e v).val = A.idx y := congrArg Subtype.val hv
  have same := BinaryCases.Six.distinct (cap _ e)
    (show xy 3 (B.f (e u))=xy 3 (B.f (e v)) by
      rw [ix,iy]
      exact Prod.ext ((A.row x).trans (A.row y).symm) (ha x y))
  exact A.inj.ne ne (ix.symm.trans ((congrArg (fun i => (e i).val) same).trans iy))

theorem Graph.solo (A : Graph B r s) (D : Graph B r' s) (ha : A.mono) (nd : r ≠ r') :
    A.tag ≠ D.tag := by
  intro same
  apply A.not_shared ha
  intro a
  by_cases e : r = a
  · subst a
    exact ⟨A,rfl⟩
  obtain ⟨E⟩ := B.graph a s
  exact ⟨E,A.split_tag D E nd e ha same⟩

theorem no_pair (A : Graph B r s) (D : Graph B r' s) (ha : A.mono) (hd : D.mono)
    (ne : r ≠ r') : False := by
  obtain ⟨v,v1,v2⟩ := (by decide : ∀ a b : K, ∃ c : K, a ≠ c ∧ b ≠ c) r r'
  obtain ⟨E⟩ := B.graph v s
  exact (by decide : ∀ a b c : Par, a ≠ b → a ≠ c → b ≠ c → False) _ _ _
    (A.solo D ha ne) (A.solo E ha v1) (D.solo E hd v2)

theorem impossible (T : Board) : False := by
  choose p A ha using T.pick
  obtain ⟨r,u,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp [Par,K,ZMod.card])
  have pair {s t : Par} (D : Graph T r s) (E : Graph T u t) (hd : D.mono) (he : E.mono)
      (h : s=t) : False := by
    subst t
    exact no_pair D E hd he ne
  exact pair (A r) (A u) (ha r) (ha u) eq

theorem no288 : ¬ HasCap 24 288 48 := by
  rintro ⟨f,h⟩
  exact impossible ⟨f,h⟩

#print axioms no288
end Torus.TwentyFour
