import TorusFiveBinaryIncidence

/-! Fixing the second common point by scaling the standard parameter. -/
namespace Torus.BinaryCases.Geo
variable {p : ℕ} {S A B : Finset (XY p)} {O : XY p} {F : Frame p}
  {C E : ZMod p → V p} {a b d : ZMod p}

def scale (r : ZMod p) (x : V p) : V p :=
  (x.1,r*x.2.1,r^2*x.2.2)

variable [Fact p.Prime]

theorem Spans.stretch (h : Spans F) {r : ZMod p} (hr : r ≠ 0) : Spans (scale r ∘ F) := by
  intro f hf
  obtain ⟨⟨u,v,w⟩,e⟩ := h f hf
  refine ⟨(u,v/r,w/r^2),fun x => ?_⟩
  rw [e]
  simp only [Function.comp_apply,dot,scale]
  field_simp

theorem Trace.stretch (T : Trace S O F C) {u r : ZMod p} (hu : u ≠ 0)
    (h : ∀ t, Ray (scale r (C (u*t))) (E t)) :
    Nonempty (Trace S O (scale r ∘ F) E) := by
  refine ⟨⟨fun t => T.pt (u*t),fun _ => T.mem _,fun _ => T.away _,?_,?_⟩⟩
  · intro x hx ne
    obtain ⟨s,e⟩ := T.cover _ hx ne
    exact ⟨s/u,by rw [mul_div_cancel₀ _ hu,e]⟩
  · intro t
    obtain ⟨q,hq,eq⟩ := T.rep (u*t)
    apply Ray.chain _ (h t)
    refine ⟨q,hq,?_⟩
    rw [Function.comp_apply,eq]
    simp only [scale,sm,Prod.mk.injEq]
    exact ⟨trivial,by ring,by ring⟩

theorem Trace.stretch_mono (T : Trace S O F mono) {u : ZMod p} (hu : u ≠ 0) :
    Nonempty (Trace S O (scale u⁻¹ ∘ F) mono) := by
  apply T.stretch hu
  intro t
  exact ⟨1,one_ne_zero,by simp [scale,mono,sm,mul_pow,hu]⟩

theorem Display.para_root (m : Display A B O (para a b d)) {t : ZMod p}
    (ht : rp a b d t = 0) :
    Display A B O (para a (2*a*t+b-2*t) 0) := by
  obtain ⟨G,span,⟨X⟩,⟨Y⟩⟩ := m
  refine ⟨shift t ∘ G,span.shifted t,X.move_mono t,?_⟩
  apply Y.move (v:=t) (u:=1) one_ne_zero
  intro u
  refine ⟨1,one_ne_zero,?_⟩
  simp only [shift,para,sm,Prod.mk.injEq]
  unfold rp quad at ht
  exact ⟨by ring,by ring,by linear_combination -ht⟩

theorem Display.hyper_root (m : Display A B O (hyper a b d)) {t : ZMod p}
    (nd : d ≠ 0) (ht : rh a b d t = 0) :
    ∃ a' d' : ZMod p, d' ≠ 0 ∧ Display A B O (hyper a' (1-a'-d') d') := by
  obtain ⟨G,span,⟨X⟩,⟨Y⟩⟩ := m
  unfold rh at ht
  have tn : t ≠ 0 := by intro e; simp [e,nd] at ht
  have inv := inv_ne_zero tn
  have hb : 1 - a/t - d/t^3 = b/t^2 := by
    field_simp
    linear_combination ht
  refine ⟨a/t,d/t^3,div_ne_zero nd (pow_ne_zero _ tn),?_⟩
  rw [hb]
  refine ⟨scale t⁻¹ ∘ G,span.stretch inv,X.stretch_mono tn,?_⟩
  apply Y.stretch inv
  intro u
  refine ⟨t⁻¹,inv,?_⟩
  simp only [scale,hyper,sm,Prod.mk.injEq,mul_one]
  refine ⟨trivial,trivial,?_⟩
  field_simp

#print axioms Display.para_root
#print axioms Display.hyper_root
end Torus.BinaryCases.Geo
