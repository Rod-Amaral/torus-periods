import TorusFivePairedCost

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u : ℤ} {S T : Finset (ZMod p)}

theorem Fork.distinct (d : Fork B z b l u S T) (odd : 2<p) (f : Column B z b F)
    {r s : ZMod p} (rs : r≠s) : ¬Agree (a+1+l) (B.y (F r)) (B.y (F s)) := by
  intro e
  let R := B.around z l b r
  let V := B.around z l b s
  let U := insert (F s) (R∪V)
  have both {j t} (hj : j∈B.around z l b t) :
      B.X j=t ∧ B.Y j=z ∧ ¬Agree (a+1) b (B.x j) := by
    obtain ⟨x,y,_,n⟩ := (mem_filter.mp hj).2
    exact ⟨x,y,n⟩
  have dis : Disjoint R V := disjoint_left.mpr fun _ hr hs =>
    rs ((both hr).1.symm.trans (both hs).1)
  have out (t) : F t∉R∪V := by
    intro ht
    rcases mem_union.mp ht with h|h <;> exact (both h).2.2 (f.loc t).symm
  have avoid : F r∉U := by
    intro hr
    rcases mem_insert.mp hr with h|h
    · exact rs ((f.x r).symm.trans ((congrArg B.X h).trans (f.x s)))
    exact out r h
  have total := B.collision_budget odd (F r) U avoid (by
    intro j hj
    rw [f.y]
    rcases mem_insert.mp hj with rfl|h
    · exact f.y s
    rcases mem_union.mp h with h|h <;> exact (both h).2.1) (B.map (F s)) (by
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact Or.inr rfl
    rcases mem_union.mp h with h|h
    · exact Or.inl (d.repeated odd f h)
    exact Or.inr (d.repeated odd f h))
  unfold U at total
  rw [sum_insert (out s),sum_union dis] at total
  have h := d.low
  have i := bill_same (P:=B.f (F r)) (Q:=B.f (F s)) h ((f.loc r).trans (f.loc s).symm) e
  have j := d.cost odd f (r:=r) (s:=r) (by rfl)
  have k := d.cost odd f (r:=r) (s:=s) (down e (by omega))
  have small := (Nat.add_le_add i (Nat.add_le_add j k)).trans total
  rw [←add_mul,←add_mul] at small
  have := Nat.le_of_mul_le_mul_right small (by positivity)
  omega

theorem Fork.sparse (d : Fork B z b l u S T) (odd : 2<p) (f : Column B z b F)
    {U : Finset (ZMod p)} (same : ∀ r∈U, Agree l u (B.y (F r))) :
    U.card ≤ W a := by
  let code (r : ZMod p) : ZMod (W a) := ((B.y (F r)-u)/(2:ℤ)^l : ℤ)
  have inj : Set.InjOn code U := by
    intro r hr s hs e
    by_contra rs
    apply d.distinct odd f rs
    have eq (i) (hi : i∈U) := Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp (same i hi))
    have mod := (ZMod.intCast_eq_intCast_iff ..).mp e
    have h : _ ≡ _ [ZMOD (2:ℤ)^l*↑(W a)] := mod.mul_left'
    simp only [W,Nat.cast_pow,Nat.cast_ofNat,eq r hr,eq s hs] at h
    rw [Agree,add_comm,pow_add]
    simpa using h.add_right u
  rw [←card_image_of_injOn inj]
  exact (card_le_univ _).trans_eq (ZMod.card _)

#print axioms Fork.sparse
end Torus.Paired
