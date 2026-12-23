import TorusFiveTwinPerfect
namespace Torus.Mirror
open Finset
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p

def good (t : P) := t≠0 ∧ t≠1
def mirror (b : Bool) (t : P) : P := if b then 1-t else t

def restricted (g : Q→P) (t : P) (h : Q→Q) :=
  ∀ i j k, t*g i≠1 → t*g j≠1 → t*g k≠1 → i≠j → i≠k → j≠k →
    (h j-h i)*(k-i)≠(h k-h i)*(j-i)

structure Scene (q p : ℕ) [Fact q.Prime] [Fact p.Prime] where
  big : 43≤q
  twin : p=q+2
  g : ZMod q → ZMod p
  inj : Function.Injective g
  ok : ∀ i, good (g i)
  Y : ZMod p → ZMod q → ZMod q
  disjoint : ∀ s t, good s → good t → ∀ i, Y s i=Y t i → s=t
  poly : ∀ s, ∃ a b c, a≠0 ∧ ∀ x, Y s x=a*x^2+b*x+c
  arcs : ∀ t, t≠0 → ∀ b : Bool, restricted g t (fun i => Y (mirror b (t*g i)) i)

variable (S : Scene q p)
theorem Scene.onto {t:P} (ok : good t) : ∃ i, S.g i=t := by
  let V := (univ.erase (0:P)).erase 1
  have cnt : V.card=q := by
    have e := card_erase_add_one (mem_univ (0:P))
    have f := card_erase_add_one (show (1:P)∈univ.erase 0 by simp)
    rw [card_univ,ZMod.card] at e
    unfold V
    have := S.twin
    omega
  have all : univ.image S.g=V := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      simp [V,(S.ok i).1,(S.ok i).2]
    rw [cnt,card_image_of_injective _ S.inj,card_univ,ZMod.card]
  have mem : t∈univ.image S.g := by rw [all]; simp [V,ok.1,ok.2]
  simpa using mem_image.mp mem

def Scene.base (b : Bool) (x : Q) := S.Y (mirror b (S.g x)) x

theorem Scene.quad_base (b : Bool) :
    ∃ a d c : Q, a≠0 ∧ ∀ x, S.base b x=a*x^2+d*x+c := by
  have arc : Arc (Parabola.graph (S.base b)) := by
    intro x hx y hy z hz xy xz yz e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    have eq := S.arcs 1 one_ne_zero b i j k (by simpa using (S.ok i).2)
      (by simpa using (S.ok j).2) (by simpa using (S.ok k).2)
      (fun a => xy (by rw [a])) (fun a => xz (by rw [a])) (fun a => yz (by rw [a]))
    apply eq
    simp only [det,Parabola.pt,Scene.base] at e
    simpa only [one_mul,mul_comm] using (sub_eq_zero.mp e).symm
  exact Parabola.quadratic (by have := S.big;omega) arc

#print axioms Scene.quad_base
end Torus.Mirror
