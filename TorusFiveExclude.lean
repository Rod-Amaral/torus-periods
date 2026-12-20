import TorusFiveMeet

/-! Separated heavy cells force missing directions. The terminal layer admits no full configuration. -/
namespace Torus.Five.Core
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Core T) {i l s t h : K}

def marks (i j s t h : K) := (G.cell i j).image (fun x => (G.score s t h x : K))

theorem mark_count (ht : Valid T) (ok : s ≠ 0 ∨ G.d = 3)
    (hi : G.heavy i) (hl : G.heavy l) (il : i ≠ l) (li : G.B i = s*i+t) (ll : G.B l = s*l+t)
    {k : K} (e : G.lane i s t k = h) : 2 ≤ (G.marks i k s t h).card := by
  let V := G.paired i l s t h 0
  have inj := V.injective ht (G.regular ok _ _ _) il (G.opposite hl il ll h 0)
  apply (hi k).trans
  apply le_of_eq
  symm
  apply card_image_iff.mpr
  intro x hx y hy eq
  have mem := G.includes li e l 0
  apply inj (mem hx) (mem hy)
  change (V.Y x:K) = V.Y y
  unfold V paired
  dsimp only
  rw [G.adjust li e hx,G.adjust li e hy]
  exact congrArg (· - _) eq

theorem distinct (ht : Valid T) (ok : s ≠ 0 ∨ G.d = 3)
    (hi : G.heavy i) (hl : G.heavy l) (il : i ≠ l) (li : G.B i = s*i+t) (ll : G.B l = s*l+t)
    {k m : K} (km : k ≠ m) (ek : G.lane i s t k = h) (em : G.lane i s t m = h) : False := by
  let D := (bins (G.lane l s t)).image (shift i l h)
  have size : 3 ≤ D.card := by
    unfold D
    rw [card_image_of_injective _ (shift_inj il _)]
    exact many_bins (small_bins (hl) (G.capacity ht ok hi il.symm ll li))
  apply no_collision (G.mark_count ht ok hi hl il li ll ek) (G.mark_count ht ok hi hl il li ll em) size km
  intro v hv a ha b hb eq
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  let V := G.paired i l s t h j
  have inj := V.injective ht (G.regular ok _ _ _) il (G.opposite hl il ll h j)
  have E : x = y := by
    apply inj (G.includes li ek l j hx) (G.includes li em l j hy)
    change (V.Y x:K) = V.Y y
    unfold V paired
    dsimp only
    rw [G.adjust li ek hx,G.adjust li em hy]
    exact eq
  exact disjoint_left.mp (G.dis (i:=i) km) hx (E.symm ▸ hy)

theorem cross (ht : Valid T) (i l : K) (hi : G.heavy i) (hl : G.heavy l) (il : i ≠ l)
    (ok : sec G.B i l ≠ 0 ∨ G.d = 3) :
    miss (G.C i) (sec G.B i l) := by
  let s := sec G.B i l
  let t := G.B i - s*i
  have li : G.B i = s*i+t := by unfold t;ring
  have ll : G.B l = s*l+t := by
    have e : s*(l-i) = G.B l-G.B i := div_mul_cancel₀ _ (sub_ne_zero.mpr il.symm)
    unfold t
    linear_combination -e
  intro k m e
  by_contra km
  have q : G.lane i s t k = G.lane i s t m := congrArg (fun x => (G.carry i s t:K) + x) e
  exact G.distinct ht ok hi hl il li ll km q rfl

theorem excluded (ht : Valid T) (last : G.d = 3) (rich : ∀ i, G.heavy i) : False :=
  terminal ht G.B G.C (fun i l il => G.cross ht i l (rich i) (rich l) il (Or.inr last))
    (G.inner last rich) (G.outer last rich)

#print axioms cross
#print axioms excluded
end Torus.Five.Core
