import TorusFiveLoss
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}


theorem Deficit.bound (h:Feasible p (a+1) n z) (le:n≤a+1+(b+1))
    (v:Deficit p a b k z) :
    (a+1)*(p-1)+k < (b+1)*(p-1)+1 := by
  obtain ⟨x,hx,S,c,f,d,hd,r,ne,nr,y,hy,_,w⟩ := v
  have sub : S⊆Allowed p (b+1) := by
    rintro ⟨e,s⟩ hw
    exact allowed_iff.mpr ⟨Nat.lt_succ_of_le (f _ hw).1,Or.inl (f _ hw).2.1⟩
  let L (w:ℕ×F) := load (a+1) w.1 w.2 z x
  have g : (a+1)*(p-1)*p^a ≤ ∑ t∈Allowed p (b+1), L t := atom_total h.lip _ _ _
  rw [←sum_sdiff sub,sum_eq_zero (show ∀ t∈S, L t=0 from fun t ht => (f t ht).2.2.1),add_zero] at g
  have t : ∑ u∈Allowed p (b+1) \ S, L u < ∑ _u∈Allowed p (b+1) \ S, p^a := by
    apply sum_lt_sum
    · rintro ⟨e,s⟩ hu
      rcases (allowed_iff.mp (mem_sdiff.mp hu).1).2 with ns | he
      · exact load_any h.free hx ns
      exact top_limit h.free (by omega) hx s
    exact ⟨(d,r),mem_sdiff.mpr ⟨allowed_iff.mpr ⟨Nat.lt_succ_of_le hd,.inl nr⟩,ne⟩,
      w.trans_le (load_any h.free hy nr)⟩
  rw [sum_const,smul_eq_mul] at t
  have l := Nat.lt_of_mul_lt_mul_right (g.trans_lt t)
  have size := card_sdiff_add_card_eq_card sub
  rw [allowed_size (by omega)] at size
  omega

theorem Deficit.add_units {U:Finset (ZMod p)}
    (h:Feasible p (a+2) n z) (q:Quiet p (a+1) (child z i))
    (miss:∀ r∈U,∀ x<p^(a+1),Shield p (a+1) 0 z (put i x) r)
    (v:Deficit p a b k (child z i)) :
    Deficit p (a+1) b (U.card+k) z := by
  obtain ⟨x,hx,S,c,f,d,hd,r,ne,g⟩ := v
  let J (s:F) := ((0:ℕ),s)
  have inj : Function.Injective J := fun _ _ e => congrArg Prod.snd e
  have split : Disjoint (U.image J) S := by
    apply disjoint_left.mpr
    intro w hw h
    obtain ⟨s,_,rfl⟩ := mem_image.mp hw
    exact (Nat.lt_irrefl 0) ((f _ h).2.pos q)
  refine ⟨put i x,put_lt i hx,U.image J ∪ S,by rw [card_union_of_disjoint split,
    card_image_of_injective _ inj,c],?_,d,hd,r,?_,g.branch h.lip⟩
  · intro w hw
    rcases mem_union.mp hw with a|a
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp a
      exact ⟨Nat.zero_le _,miss _ hs x hx⟩
    exact ⟨(f w a).1,(f w a).2.branch h⟩
  intro t
  obtain ⟨s,_,eq⟩ := mem_image.mp ((mem_union.mp t).resolve_right ne)
  exact (g.pos q).ne (congrArg Prod.fst eq)

#print axioms Deficit.add_units
#print axioms Deficit.bound
end Torus.Pencil
