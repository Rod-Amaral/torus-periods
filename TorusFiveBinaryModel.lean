import TorusFiveBinaryRebase
import TorusFiveBinarySound

/-! Any second-level counterexample must pass the incidence tests. -/
namespace Torus.BinaryCases.Geo
open Finset
variable {p : ℕ}

theorem normalize {A B : Finset (XY p)} {O : XY p} (hp : p.Prime) (ho : 2 < p)
    (ha : Arc A) (ca : A.card = p+1) (oa : O ∈ A)
    (hb : Arc B) (cb : B.card = p+1) (ob : O ∈ B) :
    (∃ a b d : ZMod p, a ≠ 0 ∧ Display A B O (para a b d)) ∨
    (∃ a b d : ZMod p, d ≠ 0 ∧ Display A B O (hyper a b d)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨C⟩ := axes hp ho ha ca oa
  obtain ⟨D⟩ := axes hp ho hb cb ob
  obtain ⟨w,x,y,z,l,m,n,det,nz,⟨E⟩⟩ := compare_axes C D
  by_cases h : x = 0
  · subst x
    exact Or.inl (flat C E det nz)
  exact Or.inr (crossing C E det nz h)

theorem normal (P : Couple p) :
    (∃ a b d : ZMod p, a ≠ 0 ∧ Model P (para a b d)) ∨
    (∃ a b d : ZMod p, d ≠ 0 ∧ Model P (hyper a b d)) := by
  exact normalize P.hp (by have := P.large; omega) P.ha P.ca P.oa P.hb P.cb P.ob

def Recognize (E : ZMod p → V p) (R : Root p) :=
  ∀ t, R t = 0 ↔ ∃ u, Ray (mono t) (E u)

def Hits (E : ZMod p → V p) (L : Chord p) :=
  ∀ x y t, L x y t = 0 → vol (mono x) (mono y) (E t) = 0

variable [Fact p.Prime] {E : ZMod p → V p} {F : Frame p} {R : Root p} {L : Chord p}
  {P : Couple p} {S : Finset (XY p)} {O : XY p}

theorem Trace.inj (T : Trace S O F mono) : Function.Injective T.pt := by
  intro i j e
  have ri := T.rep i
  rw [e] at ri
  exact mono_ne (ri.flip.chain (T.rep j))

theorem root_iff {U : Finset (XY p)} (a : Spans F) (A : Trace S O F mono) (B : Trace U O F E)
    (test : Recognize E R) (t : ZMod p) : R t = 0 ↔ A.pt t ∈ U := by
  rw [test]
  constructor
  · rintro ⟨u,h⟩
    have e := a.same (((A.rep t).chain h).chain (B.rep u).flip)
    rw [e]
    exact B.mem u
  intro h
  obtain ⟨u,eu⟩ := B.cover _ h (A.away t)
  have e := B.rep u
  rw [eu] at e
  exact ⟨u,(A.rep t).flip.chain e⟩

theorem shared_iff (a : Spans F) (A : Trace P.A P.O F mono) (B : Trace P.B P.O F E)
    (test : Recognize E R) (t : ZMod p) : R t = 0 ↔ A.pt t ∈ P.B :=
  root_iff a A B test t

theorem Model.one (v : Model P E) (test : Recognize E R) : AtMostOne R := by
  obtain ⟨F,a,⟨A⟩,⟨B⟩⟩ := v
  intro x y hx hy
  have hx' := (shared_iff (P:=P) a A B test x).mp hx
  have hy' := (shared_iff (P:=P) a A B test y).mp hy
  by_contra ne
  have low : 2 < (P.A ∩ P.B).card := two_lt_card_iff.mpr
    ⟨A.pt x,A.pt y,P.O,mem_inter.mpr ⟨A.mem x,hx'⟩,mem_inter.mpr ⟨A.mem y,hy'⟩,
      mem_inter.mpr ⟨P.oa,P.ob⟩,A.inj.ne ne,A.away x,A.away y⟩
  exact (not_lt.mpr P.few) low

theorem Model.paint (v : Model P E) (test : Recognize E R) (edges : Hits E L) : Paint R L := by
  obtain ⟨F,a,⟨A⟩,⟨B⟩⟩ := v
  obtain ⟨tint,h⟩ := P.left
  have hs := shared_iff (P:=P) a A B test
  refine ⟨tint ∘ A.pt,?_⟩
  intro x y t ne rx ry eq
  exact h _ (A.mem x) (mt (hs x).mpr rx) _ (A.mem y) (mt (hs y).mpr ry)
    (A.inj.ne ne) _ (B.mem t) (a.line (A.rep x) (A.rep y) (B.rep t) (edges x y t eq))

#print axioms normal
#print axioms Model.one
#print axioms Model.paint
end Torus.BinaryCases.Geo
