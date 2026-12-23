import TorusFivePairedNearly

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

structure Range (a p : ℕ) : Prop where
  pos : 1≤a
  large : 31≤p
  wide : W a+2*a<p

omit [Fact p.Prime] in
theorem Range.odd (h : Range a p) : 2<p := lt_of_lt_of_le (by decide) h.large

omit [Fact p.Prime] in
theorem Range.repeats (h : Range a p) : 2^a+2*(a+1)<p ∧ 2+2*(a+1)<p := by
  have two : 2≤2^a := by simpa using Nat.pow_le_pow_right (by decide : 0<2) h.pos
  have hi := h.wide
  rw [W,pow_succ] at hi
  omega

theorem Column.twice (f : Column B z b F) (h : Range a p) :
    ∃ r s, r≠s ∧ Agree (a+1+a) (B.y (F r)) (B.y (F s)) := by
  obtain ⟨u,U,size,same⟩ := f.nearly h.odd h.wide le_rfl
  by_contra! no
  let code (r : ZMod p) : ZMod (2^a) := ((B.y (F r)-u)/(2:ℤ)^(a+1) : ℤ)
  have inj : Set.InjOn code U := by
    intro r hr s hs e
    by_contra rs
    apply no r s rs
    have eq (i) (hi : i∈U) := Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp (same i hi))
    have mod := (ZMod.intCast_eq_intCast_iff ..).mp e
    have q : _ ≡ _ [ZMOD (2:ℤ)^(a+1)*↑(2^a:ℕ)] := mod.mul_left'
    simp only [Nat.cast_pow,Nat.cast_ofNat,eq r hr,eq s hs] at q
    rw [Agree,pow_add]
    simpa using q.add_right u
  have bound : U.card≤2^a := by
    rw [←card_image_of_injOn inj]
    exact (card_le_univ _).trans_eq (ZMod.card _)
  have := h.repeats
  omega

theorem Column.ne (f : Column B z b F) (g : Column B z c G) (diff : ¬Agree (a+1) b c)
    (r s : ZMod p) : F r≠G s := by
  intro e
  have h := f.loc r
  rw [e] at h
  exact diff (h.symm.trans (g.loc s))

theorem Column.distinct (f : Column B z b F) (g : Column B z c G) (h : Range a p)
    (diff : ¬Agree (a+1) b c) : ¬∀ r, B.high (F r)=B.high (G r) := by
  intro same
  obtain ⟨r,s,rs,y⟩ := f.twice h
  let D : Point := (B.x (G r)-B.x (F r),B.y (G r)-B.y (F r))
  let P := B.f (F r)
  have i : F r∈B.on P D := mem_filter.mpr ⟨mem_univ _,0,by simp [P],by simp [P]⟩
  have j : G r∈B.on P D := mem_filter.mpr ⟨mem_univ _,1,by simp [P,D,Board.x],by simp [P,D,Board.y]⟩
  have l : F s∈B.on P D := by
    refine mem_filter.mpr ⟨mem_univ _,0,?_,?_⟩
    · simp only [zero_mul,P,W,Nat.cast_pow,Nat.cast_ofNat]
      simpa only [Board.x,sub_self] using ((f.loc s).trans (f.loc r).symm).sub_right (B.x (F r))
    simp only [zero_mul,P,H,Nat.cast_pow,Nat.cast_ofNat]
    simpa only [Board.y,sub_self] using y.symm.sub_right (B.y (F r))
  have ne : F r≠F s := Function.Injective.ne
    (Function.LeftInverse.injective (g:=B.X) f.x) rs
  apply B.det h.odd i j l ((g.y r).trans (f.y r).symm) ((f.y s).trans (f.y r).symm)
    (f.ne g diff _ _) ne (f.ne g diff _ _).symm
  have eq : B.map (F r)=B.map (G r) := Prod.ext ((f.x r).trans (g.x r).symm) (same r)
  rw [eq]
  simp [Torus.det]

#print axioms Column.distinct
end Torus.Paired
