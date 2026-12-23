import TorusFiveBridgeSlice
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable (h : Board q p f)
include h

theorem Board.outside :
    ∃ i:I, xy p (f i)∉oval p f (0:Q) 0 := by
  by_contra! same
  have eq (x:Q) : oval p f (0:Q) x=oval p f (0:Q) 0 := by
    refine eq_of_subset_of_card_le ?_ (by rw [(h.spectrum 0 0).2.2.1,(h.spectrum 0 x).2.2.1])
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact same i
  have many : Fintype.card Q < Fintype.card (slice f (0:Q) 0) := by
    rw [Fintype.card_coe,ZMod.card,(h.spectrum 0 0).1]
    exact h.lt.trans (Nat.lt_succ_self _)
  obtain ⟨a,b,ab,g⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i:slice f (0:Q) 0 => low q (f i)) many
  let z (v:Bool) := if v then a.val else b.val
  have distinct : Function.Injective (fun v => xy p (f (z v))) := by
    have ne : xy p (f a)≠xy p (f b) :=
      fun e => ab (Subtype.ext ((h.spectrum 0 0).2.2.2 a.property b.property e))
    intro v w
    cases v <;> cases w <;> simp [z,ne,Ne.symm ne]
  have pick (i:Q × Bool) : ∃ j:I, shear (0:Q) (f j)=i.1 ∧ xy p (f j)=xy p (f (z i.2)) := by
    have mem : xy p (f (z i.2))∈oval p f (0:Q) i.1 := by rw [eq];exact same _
    obtain ⟨j,hj,e⟩ := mem_image.mp mem
    exact ⟨j,(mem_filter.mp hj).2,e⟩
  choose r rr er using pick
  have inj : Function.Injective r := by
    intro i j e
    exact Prod.ext (by rw [←rr i,←rr j,e]) (distinct (by dsimp only;rw [←er i,←er j,e]))
  have fixed (i) : low q (f (r i))=low q (f a) := by
    rw [h.fixed (er i)]
    simp only [z]
    split <;> first | rfl | exact g.symm
  have line (i j k:Q×Bool) :
      det (xy p (f (r i))) (xy p (f (r j))) (xy p (f (r k)))=0 := by
    rw [er,er,er]
    cases i.2 <;> cases j.2 <;> cases k.2 <;> simp [z,det,mul_comm]
  have bd := h.limit r inj fixed line
  rw [Fintype.card_prod,ZMod.card,Fintype.card_bool] at bd
  have := h.odd
  omega

#print axioms Board.outside
end Torus.Bridge
