import TorusFiveStripSections
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

def Common (p : ℕ) (f : I→Point) (u : Q) :=
  ∀ r : ZMod p, ∃ i, low q (f i)=u ∧ col p (f i)=r

theorem Grid.single (h : Grid q p f) {i j : I}
    (x : col q (f i)=col q (f j)) (u : low q (f i)=low q (f j))
    (r : col p (f i)=col p (f j)) : i=j :=
  h.unique (t:=0) x u (by simp [shear,r])

theorem Grid.fixed (h : Grid q p f) {i j : I}
    (x : col q (f i)=col q (f j)) (u : low q (f i)=low q (f j)) :
    low p (f i)=low p (f j) := by
  by_contra n
  let t := (col p (f i)-col p (f j))/(low p (f i)-low p (f j))
  have g : t*(low p (f i)-low p (f j))=col p (f i)-col p (f j) :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr n)
  have e := h.unique (t:=t) x u (by unfold shear;linear_combination -g)
  exact n (by rw [e])

theorem Grid.common (h : Grid q p f) (i : I) (missing : ¬Common q f (low p (f i))) :
    Common p f (low q (f i)) := by
  unfold Common at missing
  push Not at missing
  obtain ⟨x,hx⟩ := missing
  choose g gx gu gt using fun t => h.send i t x
  have inj : Function.Injective (fun t => col p (f (g t))) := by
    intro t s eq
    have same := h.single ((gx t).trans (gx s).symm) ((gu t).trans (gu s).symm) eq
    have ne : low p (f (g s))≠low p (f i) := fun e => hx (g s) e (gx s)
    have a := gt t
    rw [same] at a
    have b := gt s
    unfold shear at a b
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination b - a
  intro r
  obtain ⟨t,ht⟩ := Finite.surjective_of_injective inj r
  exact ⟨g t,gu t,ht⟩

theorem Grid.at_common (h : Grid q p f) {u : Q} (s : Common p f u)
    (x : Q) (r : P) :
    ∃ i, col q (f i)=x ∧ low q (f i)=u ∧ col p (f i)=r := by
  obtain ⟨i,ui,ri⟩ := s r
  obtain ⟨j,xj,uj,rj⟩ := h.send i 0 x
  exact ⟨j,xj,uj.trans ui,by simpa [shear,ri] using rj⟩

#print axioms Grid.common
end Torus.Strips
