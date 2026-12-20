import TorusFiveFan

/-! A third digit confined to one block sees every nonzero slope. -/
namespace Torus.Five.Profile.Sheet
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Sheet T) {x y i j k c h s : K} {u v : I}

def exclusive (x h : K) := ∀ v : I, (v.val:K) ≠ x → P.A v ≠ h

def other (x : K) := univ.filter fun v : I => (v.val:K) ≠ x
def omitting (s : K) := univ.filter fun v : I => (v.val:K) ≠ 0 ∧ (v.val:K) ≠ s

set_option maxHeartbeats 600000 in
theorem sizes : (∀ x, (other x).card=100) ∧ (∀ s, s ≠ 0 → (omitting s).card=75) := by
  decide +kernel

theorem full_slants (ht : Valid T) (p : P.has x h) (own : P.exclusive x h) (sn : s ≠ 0) :
    s ∈ (P.block x).slants h := by
  by_contra absent
  have cap : (other x).card ≤ (omitting s).card := by
    apply P.capacity ht p
    intro v hv
    have d : (v.val:K) ≠ x := (mem_filter.mp hv).2
    let r := (P.A v-h)/((v.val:K)-x)
    have rn : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr (own v d)) (sub_ne_zero.mpr d)
    have eq : P.A v=h+r*((v.val:K)-x) := by
      unfold r
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr d)]
      ring
    have ne : r ≠ s := fun e => absent (P.slant _ _ _ sn d (e ▸ eq))
    exact ⟨d,r,rn,eq,fun _ e => mem_filter.mpr ⟨mem_univ _,by rw [e];exact rn,by rw [e];exact ne⟩⟩
  rw [sizes.1,sizes.2 s sn] at cap
  omega

#print axioms full_slants
end Torus.Five.Profile.Sheet
