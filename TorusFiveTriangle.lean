import TorusFiveUpper

/-! Any three large terminal cells need three different joining directions. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {i j k : K}

theorem Stack.angle (G : Stack T) (ht : Valid T)
    (si : 3 ≤ (G.row i).card) (sj : 3 ≤ (G.row j).card) (sk : 3 ≤ (G.row k).card)
    (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k) : sec G.c i j ≠ sec G.c i k := by
  intro e
  let s := sec G.c i j
  let b := G.c i-s*i
  have through (r : K) (ri : r ≠ i) (p : sec G.c i r=s) : G.c r = s*r+b := by
    have q : s*(r-i) = G.c r-G.c i := by rw [← p,sec,div_mul_cancel₀ _ (sub_ne_zero.mpr ri)]
    unfold b
    linear_combination -q
  let m := fun r => ((G.view s b).col r).card
  have big (r : K) (size : 3 ≤ (G.row r).card) (hr : G.c r=s*r+b) : 3 ≤ m r := size.trans (card_le_card (G.sub hr))
  have a := big i si (by unfold b;ring)
  have c := big j sj (through _ ji rfl)
  have d := big k sk (through _ ki e.symm)
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) a)
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) c)
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  have rules : Rules m := (G.view s b).rules ht (Or.inr G.last) hx hy
    (by rw [ex,ey];exact ji.symm)

  have := rules.three i j k ji.symm ki.symm jk (by omega) (by omega) (by omega)
  omega


theorem sec_equal (f : K → K) (i j : K) : sec f i j = sec f j i := by
  unfold sec
  rw [← neg_sub (f j) (f i),← neg_sub j i,neg_div_neg_eq]

theorem Stack.triangle (G : Stack T) (ht : Valid T)
    {D : Finset K} (small : D.card ≤ 2)
    (si : 3 ≤ (G.row i).card) (sj : 3 ≤ (G.row j).card) (sk : 3 ≤ (G.row k).card)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : sec G.c i j ∈ D) (b : sec G.c i k ∈ D) (c : sec G.c j k ∈ D) : False := by
  have ab := G.angle ht si sj sk ij.symm ik.symm jk
  have ac := G.angle ht sj si sk ij jk.symm ik
  rw [sec_equal G.c j i] at ac
  have bc := G.angle ht sk si sj ik jk ij
  rw [sec_equal G.c k i,sec_equal G.c k j] at bc
  have sub : ({sec G.c i j,sec G.c i k,sec G.c j k}:Finset K) ⊆ D := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with e|e|e <;> rw [e] <;> assumption
  have e := (card_le_card sub).trans small
  rw [card_insert_of_notMem (by simp [ab,ac]),card_pair bc] at e
  omega

namespace Band
variable {G H : Band T 1}

theorem Peer.limit (p : Peer G H) (ht : Valid T) (c : K) :
    (univ.filter (fun i => 3 ≤ (fiber (G.val i) c).card)).card ≤ 2 := by
  obtain ⟨R,hr⟩ := upper ht c (p.no_full ht c)
  have size (i : K) (h : G.full c i) : 3 ≤ (R.row i).card := by
    rw [hr i h,cells_size]
    exact h
  have among (i j : K) (a : G.full c i) (b : G.full c j) (ne : i ≠ j) :
      sec R.c i j ∈ G.across H c := by
    rw [← p.saturated ht a,mem_avail]
    intro k hk
    have e : G.idx i k ∈ R.row i := by
      rw [hr i a]
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
    obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) (size j b))
    exact R.cross ne.symm e hy
  by_contra! more
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw⟩ := Slice.get_three _ more
  have a : G.full c u := (mem_filter.mp hu).2
  have b : G.full c v := (mem_filter.mp hv).2
  have d : G.full c w := (mem_filter.mp hw).2
  have ub : (G.across H c).card ≤ 2 := by rw [p.size,p.two ht]
  exact R.triangle ht ub (size u a) (size v b) (size w d) uv uw vw
    (among _ _ a b uv) (among _ _ a d uw) (among _ _ b d vw)

#print axioms Peer.limit
end Band
end Torus.Five.Profile
