import TorusFiveTeam

/-! A four-to-one split forces all the other pairs onto two lines. -/
namespace Torus.Five.Profile.Board
open Torus.Pencil Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T) {x y i j k b c : K}

def alternatives (b x : K) := ∃ h l, h ≠ l ∧ P.found x b h ∧ P.found x b l

theorem alternatives.other {P : Board T} (p : P.alternatives b x) (h : K) :
    ∃ c, c ≠ h ∧ P.found x b c := by
  obtain ⟨r,l,ne,u,v⟩ := p
  by_cases e : r=h
  · exact ⟨l,e ▸ ne.symm,v⟩
  exact ⟨r,e,u⟩

def along (b x h : K) := ∀ y z u v, y ≠ x → z ≠ x → u ≠ h → v ≠ h →
    P.found y b u → P.found z b v → (u-h)*(z-x)=(v-h)*(y-x)

variable {P : Board T} {h l r u v w z : K} {m : ℕ} {f : P.solid b x}

theorem Binary.along (p : P.Binary f h l m) (ht : Valid T) (large : 4 ≤ m) :
    P.along b x h := by
  have n := p.bound ht
  have small : ((P.whole f).slants h).card ≤ 1 := by omega
  intro y z u v yx zx uh vh a d
  exact (div_eq_div_iff (sub_ne_zero.mpr yx) (sub_ne_zero.mpr zx)).mp
    (card_le_one.mp small _ (P.reach f yx a uh) _ (P.reach f zx d vh))

theorem along.present (p : P.along b x h) (yx : y ≠ x) (a : P.alternatives b y) :
    P.found y b h := by
  obtain ⟨u,v,ne,hu,hv⟩ := a
  by_contra no
  have eq := p y y u v yx yx (fun e => no (e ▸ hu)) (fun e => no (e ▸ hv)) hu hv
  exact ne (sub_left_inj.mp (mul_right_cancel₀ (sub_ne_zero.mpr yx) eq))

theorem along.unique (p : P.along b x h) (q : P.along b y l)
    (a : P.alternatives b z) (d : P.alternatives b w)
    (zx : z ≠ x) (wx : w ≠ x) (zy : z ≠ y) (wy : w ≠ y) (zw : z ≠ w) : x=y := by
  have eq : h=l := by
    by_contra! e
    have r := p z w l l zx wx e.symm e.symm (q.present zy a) (q.present wy d)
    exact zw (sub_left_inj.mp (mul_left_cancel₀ (sub_ne_zero.mpr e.symm) r)).symm
  subst l
  obtain ⟨u,uh,hu⟩ := a.other h
  obtain ⟨v,vh,hv⟩ := d.other h
  exact unique_ratio zw (sub_ne_zero.mpr uh) (p z w u v zx wx uh vh hu hv)
    (q z w u v zy wy uh vh hu hv)

#print axioms along.unique
end Torus.Five.Profile.Board
