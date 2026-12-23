import TorusFiveArborOrbitRaySkySeed
namespace Torus.Duplex.Sky
open Fill Finset Dusk
open scoped Classical
noncomputable section
variable {q k d n h:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {u v w:ZMod q}

variable {i j l:Shade d} {a b:Fin k} {z z':Pool k d}
def nearZero (z:Pool k d) (r:ℕ):Prop:=z.val≡0 [MOD 2^r]

theorem inside_base (k:ℕ) (u:Shade (d+1)):nearZero (inside k u) k:=
  Nat.modEq_zero_iff_dvd.mpr ⟨u.val,rfl⟩

theorem tag_base (k:ℕ) (i:Shade d):nearZero (tag k i) (k+1):=by
  apply Nat.modEq_zero_iff_dvd.mpr
  refine ⟨i.val,?_⟩
  change 2^k*(2*i.val)=_
  rw [pow_succ,mul_assoc]

theorem tag_first (k:ℕ) (i:Shade d):nearZero (tag k i) k:=inside_base _ _

theorem edge_first (k d:ℕ):nearZero (edge k d) k:=inside_base _ _

theorem small_far (d:ℕ) (a:Fin k):¬nearZero (small d a) k:=by
  have H:2^a.val<2^k:=Nat.pow_lt_pow_right (by decide:1<2) a.isLt
  intro E
  have V:2^a.val=0:=Nat.ModEq.eq_of_lt_of_lt E H (by positivity)
  exact (Nat.ne_of_gt (show 0<2^a.val by positivity)) V

theorem edge_far (k d:ℕ):¬nearZero (edge k d) (k+1):=by
  intro E
  have J:(edge k d).val<2^(k+1):=by
    rw [edge_val]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have V:=Nat.ModEq.eq_of_lt_of_lt E J (by positivity)
  exact edge_ne k d (Fin.ext V)

theorem from_base (H:nearZero z k):∃i:Shade (d+1),z=inside k i:=by
  obtain ⟨r,R⟩:=Nat.modEq_zero_iff_dvd.mp H
  have B:r<2^(d+1):=by
    by_contra! L
    have X:=Nat.mul_le_mul_left (2^k) L
    rw [←R,←pow_add] at X
    exact z.isLt.not_ge X
  exact ⟨⟨r,B⟩,Fin.ext R⟩

theorem spare_far (H:z∈spares k d):¬nearZero z k:=by
  intro E
  obtain ⟨i,rfl⟩:=from_base E
  exact mem_compl.mp H (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

theorem spare_ne (H:z∈spares k d) (a:Fin k):z≠small d a:=by
  intro E
  exact mem_compl.mp H (mem_union_right _ (mem_image.mpr ⟨a,mem_univ _,E.symm⟩))

theorem spare_count (k d:ℕ):(spares k d).card=2^(k+(d+1))-(2^(d+1)+k):=by
  have D:Disjoint (univ.image (inside (d:=d) k)) (univ.image (small (k:=k) d)):=by
    apply disjoint_left.mpr
    intro x X Y
    obtain ⟨i,_,rfl⟩:=mem_image.mp X
    obtain ⟨a,_,E⟩:=mem_image.mp Y
    exact small_far d a (by rw [E];exact inside_base k i)
  rw [spares,card_compl,card_union_of_disjoint D,
    card_image_of_injective _ (inside_inj k d),card_image_of_injective _ (small_inj k d),
    card_univ,card_univ]
  simp [Pool,Shade]

end
end Torus.Duplex.Sky
