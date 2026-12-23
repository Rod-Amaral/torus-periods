import TorusFiveSixFinal

/-! The three groups of four directions on the square of side eight. -/
namespace Torus.Eight
open Finset
abbrev H := ZMod 8
abbrev V := H × H
abbrev D := H ⊕ Fin 4

def low (x : V) : V := (4*x.1,4*x.2)
def mid (x : V) : V := (2*x.1,2*x.2)
def colors : Finset V := univ.image low
def dir : D → V
  | .inl t => (1,t)
  | .inr u => (2*(u.val:H),1)

def val (d : D) (x : V) : H := (dir d).1*x.2-(dir d).2*x.1
def slots (x : V) : Finset D := univ.filter (fun d => val d x=0)
def block (t : V) : Finset D := univ.filter (fun d => low (dir d) = t)

theorem low_sub (x y : V) : low (x-y)=low x-low y := by
  ext <;> simp [low,mul_sub]
theorem mid_sub (x y : V) : mid (x-y)=mid x-mid y := by
  ext <;> simp [mid,mul_sub]
theorem low_mem (x : V) : low x ∈ colors := mem_image_of_mem _ (mem_univ _)
theorem card_colors : colors.card=4 := by decide +kernel
theorem card_dirs : Fintype.card D=12 := by decide +kernel

theorem blocks : ∀ t : V, (block t).card ≤ 4 := by decide +kernel
theorem primitive : ∀ x : V, low x ≠ 0 → 1 ≤ (slots x ∩ block (low x)).card :=
  by decide +kernel
theorem double : ∀ x : V, low x=0 → mid x ≠ 0 →
    2 ≤ (slots x ∩ block (mid x)).card := by decide +kernel

theorem size : ∀ x : V, 1 + (if low x=0 then 1 else 0) +
    (if mid x=0 then 2 else 0) ≤ (slots x).card := by decide +kernel

theorem full : ∀ x : V, mid x=0 → ∃ t ∈ colors, t ≠ 0 ∧ 4 ≤ (slots x ∩ block t).card := by
  decide +kernel

theorem adds : ∀ a b : V, a ∈ colors → b ∈ colors → a+b ∈ colors := by
  intro a b ha hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  have e : low x+low y=low (x+y) := by ext <;> simp [low,mul_add]
  rw [e];exact low_mem _

def proj (t x : V) : H := if t.1=0 then x.1 else if t.2=0 then x.2 else x.2-x.1

theorem proj_sub (t v w : V) : proj t (v-w)=proj t v-proj t w := by
  unfold proj
  split_ifs <;> simp only [Prod.fst_sub,Prod.snd_sub]
  ring

set_option maxHeartbeats 6000000 in
theorem lock : ∀ u v : V, low u=0 → mid u≠0 → low v=mid u →
    Disjoint (slots u) (slots v) → 2*proj (mid u) v=4-proj (mid u) u := by
  decide +kernel

theorem straight : ∀ t x : V, t ∈ colors → t ≠ 0 → low x=0 → 2*proj t x=0 →
    mid x≠0 → mid x=t := by decide +kernel

#print axioms lock
#print axioms double
end Torus.Eight
