import TorusFiveAlong

/-! Three other blocks offering two large groups each would require
    three exterior slopes from the larger class in a constant block. -/
namespace Torus.Five.Profile.Board
open Torus.Pencil Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T) {x y i j k b c : K}

def offers (b x : K) := ∀ h, ∃ c, c ≠ h ∧ P.found x b c ∧ (P.atSecond b).Ready x c

variable {P : Board T} {h l : K} {m : ℕ} {f : P.solid b x}

theorem Binary.offers (q : P.Binary f h l m) (ht : Valid T) (small : m ≤ 3) :
    P.offers b x := by
  intro c
  by_cases e : h=c
  · exact ⟨l,e ▸ q.diff,q.found.2,q.both ht small (Or.inr rfl)⟩
  exact ⟨h,e,q.found.1,q.ready ht⟩

theorem Binary.too_many (q : P.Binary f h l m) (ht : Valid T) (S : Finset K)
    (out : x ∉ S) (num : 3 ≤ S.card) (many : ∀ y ∈ S, P.offers b y) : False := by
  have pick (y : K) : ∃ c, y ∈ S → c ≠ h ∧ P.found y b c ∧ (P.atSecond b).Ready y c := by
    by_cases hy : y ∈ S
    · obtain ⟨c,hc⟩ := many y hy h
      exact ⟨c,fun _ => hc⟩
    exact ⟨0,fun r => (hy r).elim⟩
  choose c p using pick
  let s (y : K) := (c y-h)/(y-x)
  have diff (y : K) (hy : y ∈ S) : y ≠ x := fun e => out (e ▸ hy)
  have hit (y : K) (hy : y ∈ S) : s y ∈ (P.whole f).slants h :=
    P.reach f (diff y hy) (p y hy).2.1 (p y hy).1
  have eq (y : K) (hy : y ∈ S) : c y=h+s y*(y-x) := by
    unfold s
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (diff y hy))]
    ring
  have inj : Set.InjOn s ↑S := by
    intro y hy z hz e
    have sn : s y ≠ 0 := ((P.whole f).slant.mp (hit y hy)).1
    exact (P.atSecond b).ready_trio ht (diff y hy).symm (diff z hz).symm
      (q.ready ht) (p y hy).2.2 (p z hz).2.2 sn (eq y hy) (by rw [e];exact eq z hz) q.marked
  have sub : S.image s ⊆ (P.whole f).slants h := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact hit y hy
  have bound := card_le_card sub
  rw [card_image_iff.mpr inj] at bound
  have := q.low
  have := q.bound ht
  omega

#print axioms Binary.too_many
end Torus.Five.Profile.Board
