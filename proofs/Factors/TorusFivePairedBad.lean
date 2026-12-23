import TorusFivePairedDistinct

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

noncomputable def Board.bad (B : Board a p) (z : ZMod p) (b : ℤ) :=
  univ.filter fun r : ZMod p => ∃ x y F G, Agree a b x ∧ Agree a b y ∧
    ¬Agree (a+1) x y ∧ Column B z x F ∧ Column B z y G ∧ B.high (F r)=B.high (G r)

theorem Column.bad (f : Column B z b F) (g : Column B z c G) (bc : Agree a b c)
    (n : ¬Agree (a+1) b c) {r} (e : B.high (F r)=B.high (G r)) : r∈B.bad z b :=
  mem_filter.mpr ⟨mem_univ _,_,_,_,_,Int.ModEq.refl _,bc,n,f,g,e⟩

theorem Board.bad_card (B : Board a p) (h : Range a p) (z : ZMod p) (b : ℤ) :
    (B.bad z b).card≤2 := by
  by_contra! big
  obtain ⟨t,ht⟩ := card_pos.mp (lt_trans (by decide) big)
  obtain ⟨x,y,F,G,bx,by',n,f,g,_⟩ := (mem_filter.mp ht).2
  have side {w : ℤ} {H} (bw : Agree a b w) (e : Column B z w H) : H=F ∨ H=G := by
    rcases same_side (bx.symm.trans bw) (bx.symm.trans by') n with l|r
    · exact Or.inl (f.unique e h.odd l).symm
    exact Or.inr (g.unique e h.odd r).symm
  apply f.distinct g h n
  apply f.toTrack.interp g.toTrack h.odd big
  intro r hr
  obtain ⟨u,v,C,D,bu,bv,uv,c,d,eq⟩ := (mem_filter.mp hr).2
  have ne : C≠D := by intro e;exact c.ne d uv r r (congrFun e r)
  rcases side bu c with ec|ec <;> rcases side bv d with ed|ed <;> rw [ec,ed] at eq ne
  · contradiction
  · exact eq
  · exact eq.symm
  contradiction

theorem Board.bad_eq (B : Board a p) (z : ZMod p) (bc : Agree a b c) :
    B.bad z b=B.bad z c := by
  have eq (x) : Agree a b x ↔ Agree a c x :=
    ⟨fun h => bc.symm.trans h,fun h => bc.trans h⟩
  unfold Board.bad
  simp_rw [eq]

theorem Board.clean (B : Board a p) (h : Range a p) (z : ZMod p) :
    ∃ r, ∀ b : ℤ, r∉B.bad z b := by
  let S := univ.biUnion fun i : Fin (2^a) => B.bad z i.val
  have small : S.card ≤ W a := by
    refine le_trans card_biUnion_le ?_
    have e : W a=∑ _i : Fin (2^a), (2:ℕ) := by simp [W,pow_succ]
    rw [e]
    exact sum_le_sum fun i _ => B.bad_card h z _
  obtain ⟨r,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset (ZMod p)).card by rw [card_univ,ZMod.card];have := h.wide;omega)
  refine ⟨r,?_⟩
  intro v hv
  let i := Relations.red (show 0<2^a by positivity) v
  have e : Agree a (i.val:ℤ) v := by
    simpa only [Agree,Nat.cast_pow,Nat.cast_ofNat] using Relations.red_eq
      (show 0<2^a by positivity) v
  exact out (mem_biUnion.mpr ⟨i,mem_univ _,by rw [B.bad_eq z e];exact hv⟩)

#print axioms Board.clean
end Torus.Paired
