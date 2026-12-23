import TorusFiveStripUniversal
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

def Witness (q p : ℕ) (f : I→Point) :=
  ∃ (i j : I), Common p f (low q (f i)) ∧ col q (f i)≠col q (f j) ∧
    low q (f i)=low q (f j) ∧ low p (f i)=low p (f j)

theorem Grid.wide (h : Grid q p f) (large : p<q) {u : Q} (a : Common p f u) :
    Witness q p f := by
  choose g gx gu _ using fun x => h.at_common a x 0
  obtain ⟨x,y,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x => low p (f (g x)))
    (by simpa only [ZMod.card] using large)
  exact ⟨g x,g y,by rw [gu];exact a,by rw [gx,gx];exact ne,(gu x).trans (gu y).symm,same⟩

theorem Grid.choice (h : Grid q p f) (lt : q<p) (near : p<2*q) :
    Witness q p f ∨ Witness p q f := by
  by_cases some : ∃ z : P, Common q f z
  · obtain ⟨_,hz⟩ := some
    exact Or.inr (h.swap.wide lt hz)
  let S := slice f (0:P) 0
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : S => low p (f i))
    (by rw [ZMod.card,Fintype.card_coe,h.size_slice];exact near)
  have ri : col p (f i)=0 := by simpa [shear] using (mem_filter.mp i.property).2
  have rj : col p (f j)=0 := by simpa [shear] using (mem_filter.mp j.property).2
  have r : col p (f i)=col p (f j) := ri.trans rj.symm
  have u := h.swap.fixed r e
  exact Or.inl ⟨i,j,h.common _ (fun g => some ⟨_,g⟩),fun x => ne (Subtype.ext (h.single x u r)),u,e⟩

structure Sheet (q p : ℕ) (f : I→Point) where
  u : ZMod q
  z : ZMod p
  tag : ZMod q → ZMod p
  key : ZMod q → ZMod p → I
  x : ∀ i r, col q (f (key i r))=i
  y : ∀ i r, low q (f (key i r))=u
  r : ∀ i v, col p (f (key i v))=v
  val : ∀ i v, low p (f (key i v))=tag i
  twice : ∃ i j, i≠j ∧ tag i=z ∧ tag j=z

theorem Grid.sheet (h : Grid q p f) (w : Witness q p f) : Nonempty (Sheet q p f) := by
  obtain ⟨i,j,full,ne,u,y⟩ := w
  choose k x l r using h.at_common full
  let tag (b) := low p (f (k b 0))
  refine ⟨⟨low q (f i),low p (f i),tag,k,x,l,r,?_,?_⟩⟩
  · exact fun b s => h.fixed ((x b s).trans (x b 0).symm) ((l b s).trans (l b 0).symm)
  exact ⟨_,_,ne,h.fixed (x _ 0) (l _ 0),(h.fixed (x _ 0) ((l _ 0).trans u)).trans y.symm⟩

#print axioms Grid.choice
#print axioms Grid.sheet
end Torus.Strips
