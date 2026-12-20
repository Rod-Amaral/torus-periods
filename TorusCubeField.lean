import TorusOddPowers

/-!
Squares in the prime field and three directions missed by half a conic.
-/
namespace Torus.Cube
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

theorem small_ne (n : ℕ) (hn : 0 < n) (hl : n < p) : (n : F) ≠ 0 :=
  fun h => hl.not_ge (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp h))

theorem two (hp : 7 ≤ p) : (2 : F) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using small_ne 2 (by decide) (by omega : 2 < p)

theorem odd_char (hp : 7 ≤ p) : ringChar F ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega

theorem ns_ne {a : F} (ha : ¬IsSquare a) : a ≠ 0 :=
  fun h => ha (h ▸ IsSquare.zero)

theorem ns_pow (hp : 7 ≤ p) {a : F} (ha : ¬IsSquare a) : a^(p/2) = -1 := by
  have one := FiniteField.pow_card_sub_one_eq_one a (ns_ne ha)
  have no := mt (FiniteField.isSquare_iff (odd_char hp) (ns_ne ha)).mpr ha
  rw [ZMod.card] at one no
  have odd := Nat.odd_iff.mp (Fact.out (p:=p.Prime) |>.odd_of_ne_two (by omega))
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp (show (a^(p/2))^2 = (1:F)^2 by
    rw [← pow_mul,show p/2*2=p-1 by omega,one,one_pow])).resolve_left no

theorem ns_mul (hp : 7 ≤ p) {a b : F} (ha : ¬IsSquare a) (hb : ¬IsSquare b) :
    IsSquare (a*b) := by
  apply (FiniteField.isSquare_iff (odd_char hp) (mul_ne_zero (ns_ne ha) (ns_ne hb))).mpr
  rw [ZMod.card,mul_pow,ns_pow hp ha,ns_pow hp hb,neg_mul_neg,one_mul]

theorem ns_sq_mul {a b : F} (ha : ¬IsSquare a) (hb : b ≠ 0) : ¬IsSquare (b^2*a) := by
  intro h
  have := h.div (IsSquare.sq b)
  rw [mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ hb)] at this
  exact ha this

theorem three_missing (hp : 7 ≤ p) (e : F) :
    ∃ a b c : F, IsSquare (a^2-e) ∧ IsSquare (b^2-e) ∧ IsSquare (c^2-e) ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  let s := (univ : Finset F).erase 0
  let f (u : F) := (u+e/u)/2
  have f_sq (u : F) (hu : u ∈ s) : IsSquare ((f u)^2-e) := by
    have hu' := (mem_erase.mp hu).1
    refine (isSquare_iff_exists_sq _).mpr ⟨(u-e/u)/2,?_⟩
    dsimp [f]
    have := two hp
    field_simp
    ring
  have bound : s.card ≤ 2*(s.image f).card := by
    apply card_le_mul_card_image
    intro b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    have hu' := (mem_erase.mp hu).1
    refine le_trans (card_le_card ?_) (card_le_two (a:=u) (b:=e/u))
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    have hv' := (mem_erase.mp hv).1
    simp only [mem_insert,mem_singleton]
    have eq : (v-u)*(v*u-e)=0 := by
      dsimp [f] at he
      have := two hp
      field_simp at he
      linear_combination he
    exact (mul_eq_zero.mp eq).imp sub_eq_zero.mp (fun h => (eq_div_iff hu').mpr (sub_eq_zero.mp h))
  have hs : s.card = p-1 := by simp [s,ZMod.card]
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (show 2 < (s.image f).card by omega)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  exact ⟨_,_,_,f_sq _ hx,f_sq _ hy,f_sq _ hz,ab,ac,bc⟩

end Torus.Cube
