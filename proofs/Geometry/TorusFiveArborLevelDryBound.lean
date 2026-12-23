import TorusFiveArborLevelDry
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem Dry.bound (H:Feasible p (a+1) n z) (le:n≤a+1+(b+1))
    (v:Dry p a b c z): 2*(a+1)+c<a+1+(b+1):=by
  obtain ⟨x,hx,L₀,e,he,E,s,T,d,hd,D,r,ne,nr,y,hy,_,w⟩:=v
  let S₀:=range c ×ˢ units p
  let S:=insert (e,s) S₀
  have far {k:ℕ} (ge:c≤k) (u:F):(k,u)∉S₀:=
    fun h=>ge.not_gt (mem_range.mp (mem_product.mp h).1)
  have sizeS:S.card=c*(p-1)+1:=by
    rw [show S=insert (e,s) S₀ from rfl,card_insert_of_notMem (far E s)]
    simp [S₀,units_card]
  have sub:S⊆Allowed p (b+1):=by
    rintro ⟨k,u⟩ hw
    rcases mem_insert.mp hw with heq|h
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj heq
      exact allowed_iff.mpr ⟨Nat.lt_succ_of_le he,.inl T.1⟩
    obtain ⟨l,m⟩:=mem_product.mp h
    exact allowed_iff.mpr ⟨lt_trans (mem_range.mp l) (by omega),.inl (mem_units.mp m)⟩
  have miss:(d,r)∉S:=fun h=>far D r ((mem_insert.mp h).resolve_left ne)
  have zero:∀ t∈S, load (a+1) t.1 t.2 z x=0:=by
    rintro ⟨k,u⟩ hw
    rcases mem_insert.mp hw with heq|h
    · rw [heq];exact T.2.1
    obtain ⟨l,m⟩:=mem_product.mp h
    exact L₀ k (mem_range.mp l) u (mem_units.mp m)
  let L (w:ℕ×F) := load (a+1) w.1 w.2 z x
  have g : (a+1)*(p-1)*p^a ≤ ∑ t∈Allowed p (b+1), L t := atom_total H.lip _ _ _
  rw [←sum_sdiff sub,sum_eq_zero (show ∀ t∈S, L t=0 from zero),add_zero] at g
  have t : ∑ u∈Allowed p (b+1) \ S, L u < ∑ _u∈Allowed p (b+1) \ S, p^a := by
    apply sum_lt_sum
    · rintro ⟨e,s⟩ hu
      rcases (allowed_iff.mp (mem_sdiff.mp hu).1).2 with ns | he
      · exact load_any H.free hx ns
      exact top_limit H.free (by omega) hx s
    exact ⟨(d,r),mem_sdiff.mpr ⟨allowed_iff.mpr ⟨Nat.lt_succ_of_le hd,.inl nr⟩,miss⟩,
      w.trans_le (load_any H.free hy nr)⟩
  rw [sum_const,smul_eq_mul] at t
  have l := Nat.lt_of_mul_lt_mul_right (g.trans_lt t)
  have size := card_sdiff_add_card_eq_card sub
  rw [allowed_size (by omega)] at size
  by_contra! no
  have Y:=Nat.mul_le_mul_right (p-1) (show b+1≤a+1+c by omega)
  rw [Nat.add_mul (a+1) c] at Y
  omega

#print axioms Dry.bound

end Depth

end Torus.Pencil.Arbor
